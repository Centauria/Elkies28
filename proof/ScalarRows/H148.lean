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
/-- Fully split scalar CSR row 148446, above 1143283. -/
theorem row_148446 : ordinaryPi (FullData.A.row (148446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143283) := ⟨Elkies28.K28Z041.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148446 : Fin 149155) 1143283
    Elkies28.K28Z041.datum269.translatedRoot Elkies28.K28Z041.datum270.translatedRoot Elkies28.K28Z041.datum271.translatedRoot
    Elkies28.K28Z041.datum269.exponent Elkies28.K28Z041.datum270.exponent Elkies28.K28Z041.datum271.exponent
    Elkies28.K28Z041.datum269.root Elkies28.K28Z041.datum270.root Elkies28.K28Z041.datum271.root
    88686 88687 88688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum269 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum269 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum269 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum270 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum270 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum270 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum271 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum271 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum271 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148446) =
      [(88686, 2), (88687, 2), (88688, 2)])

/-- Fully split scalar CSR row 148447, above 1143341. -/
theorem row_148447 : ordinaryPi (FullData.A.row (148447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143341) := ⟨Elkies28.K28Z041.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148447 : Fin 149155) 1143341
    Elkies28.K28Z041.datum272.translatedRoot Elkies28.K28Z041.datum273.translatedRoot Elkies28.K28Z041.datum274.translatedRoot
    Elkies28.K28Z041.datum272.exponent Elkies28.K28Z041.datum273.exponent Elkies28.K28Z041.datum274.exponent
    Elkies28.K28Z041.datum272.root Elkies28.K28Z041.datum273.root Elkies28.K28Z041.datum274.root
    88689 88690 88691
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum272 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum272 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum272 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum273 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum273 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum273 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum274 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum274 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum274 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88691, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148447) =
      [(88689, 2), (88690, 2), (88691, 2)])

/-- Fully split scalar CSR row 148448, above 1143577. -/
theorem row_148448 : ordinaryPi (FullData.A.row (148448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143577) := ⟨Elkies28.K28Z041.datum280.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148448 : Fin 149155) 1143577
    Elkies28.K28Z041.datum280.translatedRoot Elkies28.K28Z041.datum281.translatedRoot Elkies28.K28Z041.datum282.translatedRoot
    Elkies28.K28Z041.datum280.exponent Elkies28.K28Z041.datum281.exponent Elkies28.K28Z041.datum282.exponent
    Elkies28.K28Z041.datum280.root Elkies28.K28Z041.datum281.root Elkies28.K28Z041.datum282.root
    88697 88698 88699
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum280 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum280 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum280 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum281 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum281 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum281 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum282 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum282 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum282 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88699, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148448) =
      [(88697, 2), (88698, 2), (88699, 2)])

/-- Fully split scalar CSR row 148449, above 1143587. -/
theorem row_148449 : ordinaryPi (FullData.A.row (148449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143587) := ⟨Elkies28.K28Z041.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148449 : Fin 149155) 1143587
    Elkies28.K28Z041.datum283.translatedRoot Elkies28.K28Z041.datum284.translatedRoot Elkies28.K28Z041.datum285.translatedRoot
    Elkies28.K28Z041.datum283.exponent Elkies28.K28Z041.datum284.exponent Elkies28.K28Z041.datum285.exponent
    Elkies28.K28Z041.datum283.root Elkies28.K28Z041.datum284.root Elkies28.K28Z041.datum285.root
    88700 88701 88702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum283 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum283 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum283 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum284 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum284 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum284 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum285 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum285 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum285 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148449) =
      [(88700, 2), (88701, 2), (88702, 2)])

/-- Fully split scalar CSR row 148450, above 1143619. -/
theorem row_148450 : ordinaryPi (FullData.A.row (148450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143619) := ⟨Elkies28.K28Z041.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148450 : Fin 149155) 1143619
    Elkies28.K28Z041.datum287.translatedRoot Elkies28.K28Z041.datum288.translatedRoot Elkies28.K28Z041.datum289.translatedRoot
    Elkies28.K28Z041.datum287.exponent Elkies28.K28Z041.datum288.exponent Elkies28.K28Z041.datum289.exponent
    Elkies28.K28Z041.datum287.root Elkies28.K28Z041.datum288.root Elkies28.K28Z041.datum289.root
    88704 88705 88706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum287 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum287 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum287 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum288 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum288 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum288 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum289 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum289 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum289 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148450) =
      [(88704, 2), (88705, 2), (88706, 2)])

/-- Fully split scalar CSR row 148451, above 1143763. -/
theorem row_148451 : ordinaryPi (FullData.A.row (148451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143763) := ⟨Elkies28.K28Z041.datum296.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148451 : Fin 149155) 1143763
    Elkies28.K28Z041.datum296.translatedRoot Elkies28.K28Z041.datum297.translatedRoot Elkies28.K28Z041.datum298.translatedRoot
    Elkies28.K28Z041.datum296.exponent Elkies28.K28Z041.datum297.exponent Elkies28.K28Z041.datum298.exponent
    Elkies28.K28Z041.datum296.root Elkies28.K28Z041.datum297.root Elkies28.K28Z041.datum298.root
    88713 88714 88715
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum296 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum296 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum296 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum297 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum297 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum297 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum298 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum298 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum298 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88715, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148451) =
      [(88713, 2), (88714, 2), (88715, 2)])

/-- Fully split scalar CSR row 148452, above 1143893. -/
theorem row_148452 : ordinaryPi (FullData.A.row (148452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143893) := ⟨Elkies28.K28Z041.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148452 : Fin 149155) 1143893
    Elkies28.K28Z041.datum305.translatedRoot Elkies28.K28Z041.datum306.translatedRoot Elkies28.K28Z041.datum307.translatedRoot
    Elkies28.K28Z041.datum305.exponent Elkies28.K28Z041.datum306.exponent Elkies28.K28Z041.datum307.exponent
    Elkies28.K28Z041.datum305.root Elkies28.K28Z041.datum306.root Elkies28.K28Z041.datum307.root
    88722 88723 88724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum305 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum305 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum305 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum306 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum306 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum306 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum307 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum307 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum307 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148452) =
      [(88722, 2), (88723, 2), (88724, 2)])

/-- Fully split scalar CSR row 148453, above 1143977. -/
theorem row_148453 : ordinaryPi (FullData.A.row (148453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1143977) := ⟨Elkies28.K28Z041.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148453 : Fin 149155) 1143977
    Elkies28.K28Z041.datum309.translatedRoot Elkies28.K28Z041.datum310.translatedRoot Elkies28.K28Z041.datum311.translatedRoot
    Elkies28.K28Z041.datum309.exponent Elkies28.K28Z041.datum310.exponent Elkies28.K28Z041.datum311.exponent
    Elkies28.K28Z041.datum309.root Elkies28.K28Z041.datum310.root Elkies28.K28Z041.datum311.root
    88726 88727 88728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum309 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum309 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum309 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum310 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum310 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum310 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum311 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum311 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum311 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148453) =
      [(88726, 2), (88727, 2), (88728, 2)])

/-- Fully split scalar CSR row 148454, above 1144103. -/
theorem row_148454 : ordinaryPi (FullData.A.row (148454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1144103) := ⟨Elkies28.K28Z041.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148454 : Fin 149155) 1144103
    Elkies28.K28Z041.datum315.translatedRoot Elkies28.K28Z041.datum316.translatedRoot Elkies28.K28Z041.datum317.translatedRoot
    Elkies28.K28Z041.datum315.exponent Elkies28.K28Z041.datum316.exponent Elkies28.K28Z041.datum317.exponent
    Elkies28.K28Z041.datum315.root Elkies28.K28Z041.datum316.root Elkies28.K28Z041.datum317.root
    88732 88733 88734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum315 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum315 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum315 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum316 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum316 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum316 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum317 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum317 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum317 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148454) =
      [(88732, 2), (88733, 2), (88734, 2)])

/-- Fully split scalar CSR row 148455, above 1144163. -/
theorem row_148455 : ordinaryPi (FullData.A.row (148455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1144163) := ⟨Elkies28.K28Z041.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148455 : Fin 149155) 1144163
    Elkies28.K28Z041.datum321.translatedRoot Elkies28.K28Z041.datum322.translatedRoot Elkies28.K28Z041.datum323.translatedRoot
    Elkies28.K28Z041.datum321.exponent Elkies28.K28Z041.datum322.exponent Elkies28.K28Z041.datum323.exponent
    Elkies28.K28Z041.datum321.root Elkies28.K28Z041.datum322.root Elkies28.K28Z041.datum323.root
    88738 88739 88740
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum321 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum321 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum321 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum322 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum322 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum322 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum323 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum323 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum323 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88740, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148455) =
      [(88738, 2), (88739, 2), (88740, 2)])

/-- Fully split scalar CSR row 148456, above 1144223. -/
theorem row_148456 : ordinaryPi (FullData.A.row (148456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1144223) := ⟨Elkies28.K28Z041.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148456 : Fin 149155) 1144223
    Elkies28.K28Z041.datum324.translatedRoot Elkies28.K28Z041.datum325.translatedRoot Elkies28.K28Z041.datum326.translatedRoot
    Elkies28.K28Z041.datum324.exponent Elkies28.K28Z041.datum325.exponent Elkies28.K28Z041.datum326.exponent
    Elkies28.K28Z041.datum324.root Elkies28.K28Z041.datum325.root Elkies28.K28Z041.datum326.root
    88741 88742 88743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum324 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum324 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum324 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum325 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum325 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum325 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum326 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum326 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum326 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148456) =
      [(88741, 2), (88742, 2), (88743, 2)])

/-- Fully split scalar CSR row 148457, above 1144393. -/
theorem row_148457 : ordinaryPi (FullData.A.row (148457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1144393) := ⟨Elkies28.K28Z041.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148457 : Fin 149155) 1144393
    Elkies28.K28Z041.datum332.translatedRoot Elkies28.K28Z041.datum333.translatedRoot Elkies28.K28Z041.datum334.translatedRoot
    Elkies28.K28Z041.datum332.exponent Elkies28.K28Z041.datum333.exponent Elkies28.K28Z041.datum334.exponent
    Elkies28.K28Z041.datum332.root Elkies28.K28Z041.datum333.root Elkies28.K28Z041.datum334.root
    88749 88750 88751
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum332 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum332 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum332 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum333 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum333 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum333 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum334 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum334 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum334 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88751, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148457) =
      [(88749, 2), (88750, 2), (88751, 2)])

/-- Fully split scalar CSR row 148458, above 1144417. -/
theorem row_148458 : ordinaryPi (FullData.A.row (148458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1144417) := ⟨Elkies28.K28Z041.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148458 : Fin 149155) 1144417
    Elkies28.K28Z041.datum336.translatedRoot Elkies28.K28Z041.datum337.translatedRoot Elkies28.K28Z041.datum338.translatedRoot
    Elkies28.K28Z041.datum336.exponent Elkies28.K28Z041.datum337.exponent Elkies28.K28Z041.datum338.exponent
    Elkies28.K28Z041.datum336.root Elkies28.K28Z041.datum337.root Elkies28.K28Z041.datum338.root
    88753 88754 88755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum336 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum336 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum336 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum337 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum337 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum337 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum338 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum338 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum338 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148458) =
      [(88753, 2), (88754, 2), (88755, 2)])

/-- Fully split scalar CSR row 148459, above 1144483. -/
theorem row_148459 : ordinaryPi (FullData.A.row (148459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1144483) := ⟨Elkies28.K28Z041.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148459 : Fin 149155) 1144483
    Elkies28.K28Z041.datum342.translatedRoot Elkies28.K28Z041.datum343.translatedRoot Elkies28.K28Z041.datum344.translatedRoot
    Elkies28.K28Z041.datum342.exponent Elkies28.K28Z041.datum343.exponent Elkies28.K28Z041.datum344.exponent
    Elkies28.K28Z041.datum342.root Elkies28.K28Z041.datum343.root Elkies28.K28Z041.datum344.root
    88759 88760 88761
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum342 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum342 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum342 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum343 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum343 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum343 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum344 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum344 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum344 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88761, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148459) =
      [(88759, 2), (88760, 2), (88761, 2)])

/-- Fully split scalar CSR row 148460, above 1144523. -/
theorem row_148460 : ordinaryPi (FullData.A.row (148460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1144523) := ⟨Elkies28.K28Z041.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148460 : Fin 149155) 1144523
    Elkies28.K28Z041.datum347.translatedRoot Elkies28.K28Z041.datum348.translatedRoot Elkies28.K28Z041.datum349.translatedRoot
    Elkies28.K28Z041.datum347.exponent Elkies28.K28Z041.datum348.exponent Elkies28.K28Z041.datum349.exponent
    Elkies28.K28Z041.datum347.root Elkies28.K28Z041.datum348.root Elkies28.K28Z041.datum349.root
    88764 88765 88766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum347 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum347 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum347 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum348 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum348 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum348 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum349 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum349 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum349 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148460) =
      [(88764, 2), (88765, 2), (88766, 2)])

/-- Fully split scalar CSR row 148461, above 1144657. -/
theorem row_148461 : ordinaryPi (FullData.A.row (148461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1144657) := ⟨Elkies28.K28Z041.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148461 : Fin 149155) 1144657
    Elkies28.K28Z041.datum356.translatedRoot Elkies28.K28Z041.datum357.translatedRoot Elkies28.K28Z041.datum358.translatedRoot
    Elkies28.K28Z041.datum356.exponent Elkies28.K28Z041.datum357.exponent Elkies28.K28Z041.datum358.exponent
    Elkies28.K28Z041.datum356.root Elkies28.K28Z041.datum357.root Elkies28.K28Z041.datum358.root
    88773 88774 88775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum356 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum356 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum356 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum357 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum357 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum357 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum358 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum358 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum358 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148461) =
      [(88773, 2), (88774, 2), (88775, 2)])

/-- Fully split scalar CSR row 148462, above 1144667. -/
theorem row_148462 : ordinaryPi (FullData.A.row (148462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1144667) := ⟨Elkies28.K28Z041.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148462 : Fin 149155) 1144667
    Elkies28.K28Z041.datum359.translatedRoot Elkies28.K28Z041.datum360.translatedRoot Elkies28.K28Z041.datum361.translatedRoot
    Elkies28.K28Z041.datum359.exponent Elkies28.K28Z041.datum360.exponent Elkies28.K28Z041.datum361.exponent
    Elkies28.K28Z041.datum359.root Elkies28.K28Z041.datum360.root Elkies28.K28Z041.datum361.root
    88776 88777 88778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum359 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum359 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum359 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum360 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum360 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum360 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum361 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum361 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum361 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148462) =
      [(88776, 2), (88777, 2), (88778, 2)])

/-- Fully split scalar CSR row 148463, above 1144739. -/
theorem row_148463 : ordinaryPi (FullData.A.row (148463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1144739) := ⟨Elkies28.K28Z041.datum365.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148463 : Fin 149155) 1144739
    Elkies28.K28Z041.datum365.translatedRoot Elkies28.K28Z041.datum366.translatedRoot Elkies28.K28Z041.datum367.translatedRoot
    Elkies28.K28Z041.datum365.exponent Elkies28.K28Z041.datum366.exponent Elkies28.K28Z041.datum367.exponent
    Elkies28.K28Z041.datum365.root Elkies28.K28Z041.datum366.root Elkies28.K28Z041.datum367.root
    88782 88783 88784
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum365 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum365 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum365 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum366 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum366 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum366 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum367 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum367 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum367 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88784, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148463) =
      [(88782, 2), (88783, 2), (88784, 2)])

/-- Fully split scalar CSR row 148464, above 1144877. -/
theorem row_148464 : ordinaryPi (FullData.A.row (148464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1144877) := ⟨Elkies28.K28Z041.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148464 : Fin 149155) 1144877
    Elkies28.K28Z041.datum370.translatedRoot Elkies28.K28Z041.datum371.translatedRoot Elkies28.K28Z041.datum372.translatedRoot
    Elkies28.K28Z041.datum370.exponent Elkies28.K28Z041.datum371.exponent Elkies28.K28Z041.datum372.exponent
    Elkies28.K28Z041.datum370.root Elkies28.K28Z041.datum371.root Elkies28.K28Z041.datum372.root
    88787 88788 88789
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum370 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum370 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum370 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum371 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum371 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum371 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum372 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum372 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum372 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88789, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148464) =
      [(88787, 2), (88788, 2), (88789, 2)])

/-- Fully split scalar CSR row 148465, above 1144901. -/
theorem row_148465 : ordinaryPi (FullData.A.row (148465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1144901) := ⟨Elkies28.K28Z041.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148465 : Fin 149155) 1144901
    Elkies28.K28Z041.datum375.translatedRoot Elkies28.K28Z041.datum376.translatedRoot Elkies28.K28Z041.datum377.translatedRoot
    Elkies28.K28Z041.datum375.exponent Elkies28.K28Z041.datum376.exponent Elkies28.K28Z041.datum377.exponent
    Elkies28.K28Z041.datum375.root Elkies28.K28Z041.datum376.root Elkies28.K28Z041.datum377.root
    88792 88793 88794
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum375 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum375 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum375 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum376 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum376 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum376 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum377 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum377 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum377 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88794, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148465) =
      [(88792, 2), (88793, 2), (88794, 2)])

/-- Fully split scalar CSR row 148466, above 1144907. -/
theorem row_148466 : ordinaryPi (FullData.A.row (148466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1144907) := ⟨Elkies28.K28Z041.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148466 : Fin 149155) 1144907
    Elkies28.K28Z041.datum379.translatedRoot Elkies28.K28Z041.datum380.translatedRoot Elkies28.K28Z041.datum381.translatedRoot
    Elkies28.K28Z041.datum379.exponent Elkies28.K28Z041.datum380.exponent Elkies28.K28Z041.datum381.exponent
    Elkies28.K28Z041.datum379.root Elkies28.K28Z041.datum380.root Elkies28.K28Z041.datum381.root
    88796 88797 88798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum379 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum379 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum379 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum380 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum380 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum380 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum381 ∈ Elkies28.K28C443.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum381 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum381 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148466) =
      [(88796, 2), (88797, 2), (88798, 2)])

/-- Fully split scalar CSR row 148467, above 1145059. -/
theorem row_148467 : ordinaryPi (FullData.A.row (148467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145059) := ⟨Elkies28.K28Z041.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148467 : Fin 149155) 1145059
    Elkies28.K28Z041.datum388.translatedRoot Elkies28.K28Z041.datum389.translatedRoot Elkies28.K28Z041.datum390.translatedRoot
    Elkies28.K28Z041.datum388.exponent Elkies28.K28Z041.datum389.exponent Elkies28.K28Z041.datum390.exponent
    Elkies28.K28Z041.datum388.root Elkies28.K28Z041.datum389.root Elkies28.K28Z041.datum390.root
    88805 88806 88807
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum388 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum388 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum388 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum389 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum389 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum389 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum390 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum390 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum390 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88807, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148467) =
      [(88805, 2), (88806, 2), (88807, 2)])

/-- Fully split scalar CSR row 148468, above 1145143. -/
theorem row_148468 : ordinaryPi (FullData.A.row (148468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145143) := ⟨Elkies28.K28Z041.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148468 : Fin 149155) 1145143
    Elkies28.K28Z041.datum393.translatedRoot Elkies28.K28Z041.datum394.translatedRoot Elkies28.K28Z041.datum395.translatedRoot
    Elkies28.K28Z041.datum393.exponent Elkies28.K28Z041.datum394.exponent Elkies28.K28Z041.datum395.exponent
    Elkies28.K28Z041.datum393.root Elkies28.K28Z041.datum394.root Elkies28.K28Z041.datum395.root
    88810 88811 88812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum393 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum393 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum393 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum394 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum394 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum394 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum395 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum395 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum395 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148468) =
      [(88810, 2), (88811, 2), (88812, 2)])

/-- Fully split scalar CSR row 148469, above 1145203. -/
theorem row_148469 : ordinaryPi (FullData.A.row (148469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145203) := ⟨Elkies28.K28Z041.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148469 : Fin 149155) 1145203
    Elkies28.K28Z041.datum398.translatedRoot Elkies28.K28Z041.datum399.translatedRoot Elkies28.K28Z041.datum400.translatedRoot
    Elkies28.K28Z041.datum398.exponent Elkies28.K28Z041.datum399.exponent Elkies28.K28Z041.datum400.exponent
    Elkies28.K28Z041.datum398.root Elkies28.K28Z041.datum399.root Elkies28.K28Z041.datum400.root
    88815 88816 88817
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum398 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum398 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum398 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum399 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum399 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum399 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum400 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum400 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum400 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88817, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148469) =
      [(88815, 2), (88816, 2), (88817, 2)])

/-- Fully split scalar CSR row 148470, above 1145281. -/
theorem row_148470 : ordinaryPi (FullData.A.row (148470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145281) := ⟨Elkies28.K28Z041.datum403.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148470 : Fin 149155) 1145281
    Elkies28.K28Z041.datum403.translatedRoot Elkies28.K28Z041.datum404.translatedRoot Elkies28.K28Z041.datum405.translatedRoot
    Elkies28.K28Z041.datum403.exponent Elkies28.K28Z041.datum404.exponent Elkies28.K28Z041.datum405.exponent
    Elkies28.K28Z041.datum403.root Elkies28.K28Z041.datum404.root Elkies28.K28Z041.datum405.root
    88820 88821 88822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum403 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum403 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum403 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum404 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum404 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum404 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum405 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum405 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum405 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148470) =
      [(88820, 2), (88821, 2), (88822, 2)])

/-- Fully split scalar CSR row 148471, above 1145299. -/
theorem row_148471 : ordinaryPi (FullData.A.row (148471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145299) := ⟨Elkies28.K28Z041.datum407.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148471 : Fin 149155) 1145299
    Elkies28.K28Z041.datum407.translatedRoot Elkies28.K28Z041.datum408.translatedRoot Elkies28.K28Z041.datum409.translatedRoot
    Elkies28.K28Z041.datum407.exponent Elkies28.K28Z041.datum408.exponent Elkies28.K28Z041.datum409.exponent
    Elkies28.K28Z041.datum407.root Elkies28.K28Z041.datum408.root Elkies28.K28Z041.datum409.root
    88824 88825 88826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum407 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum407 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum407 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum408 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum408 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum408 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum409 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum409 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum409 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148471) =
      [(88824, 2), (88825, 2), (88826, 2)])

/-- Fully split scalar CSR row 148472, above 1145311. -/
theorem row_148472 : ordinaryPi (FullData.A.row (148472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145311) := ⟨Elkies28.K28Z041.datum410.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148472 : Fin 149155) 1145311
    Elkies28.K28Z041.datum410.translatedRoot Elkies28.K28Z041.datum411.translatedRoot Elkies28.K28Z041.datum412.translatedRoot
    Elkies28.K28Z041.datum410.exponent Elkies28.K28Z041.datum411.exponent Elkies28.K28Z041.datum412.exponent
    Elkies28.K28Z041.datum410.root Elkies28.K28Z041.datum411.root Elkies28.K28Z041.datum412.root
    88827 88828 88829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum410 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum410 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum410 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum411 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum411 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum411 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum412 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum412 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum412 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148472) =
      [(88827, 2), (88828, 2), (88829, 2)])

/-- Fully split scalar CSR row 148473, above 1145369. -/
theorem row_148473 : ordinaryPi (FullData.A.row (148473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145369) := ⟨Elkies28.K28Z041.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148473 : Fin 149155) 1145369
    Elkies28.K28Z041.datum415.translatedRoot Elkies28.K28Z041.datum416.translatedRoot Elkies28.K28Z041.datum417.translatedRoot
    Elkies28.K28Z041.datum415.exponent Elkies28.K28Z041.datum416.exponent Elkies28.K28Z041.datum417.exponent
    Elkies28.K28Z041.datum415.root Elkies28.K28Z041.datum416.root Elkies28.K28Z041.datum417.root
    88832 88833 88834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum415 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum415 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum415 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum416 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum416 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum416 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum417 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum417 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum417 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148473) =
      [(88832, 2), (88833, 2), (88834, 2)])

/-- Fully split scalar CSR row 148474, above 1145381. -/
theorem row_148474 : ordinaryPi (FullData.A.row (148474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145381) := ⟨Elkies28.K28Z041.datum419.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148474 : Fin 149155) 1145381
    Elkies28.K28Z041.datum419.translatedRoot Elkies28.K28Z041.datum420.translatedRoot Elkies28.K28Z041.datum421.translatedRoot
    Elkies28.K28Z041.datum419.exponent Elkies28.K28Z041.datum420.exponent Elkies28.K28Z041.datum421.exponent
    Elkies28.K28Z041.datum419.root Elkies28.K28Z041.datum420.root Elkies28.K28Z041.datum421.root
    88836 88837 88838
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum419 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum419 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum419 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum420 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum420 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum420 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum421 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum421 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum421 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88838, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148474) =
      [(88836, 2), (88837, 2), (88838, 2)])

/-- Fully split scalar CSR row 148475, above 1145393. -/
theorem row_148475 : ordinaryPi (FullData.A.row (148475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145393) := ⟨Elkies28.K28Z041.datum423.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148475 : Fin 149155) 1145393
    Elkies28.K28Z041.datum423.translatedRoot Elkies28.K28Z041.datum424.translatedRoot Elkies28.K28Z041.datum425.translatedRoot
    Elkies28.K28Z041.datum423.exponent Elkies28.K28Z041.datum424.exponent Elkies28.K28Z041.datum425.exponent
    Elkies28.K28Z041.datum423.root Elkies28.K28Z041.datum424.root Elkies28.K28Z041.datum425.root
    88840 88841 88842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum423 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum423 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum423 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum424 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum424 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum424 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum425 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum425 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum425 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148475) =
      [(88840, 2), (88841, 2), (88842, 2)])

/-- Fully split scalar CSR row 148476, above 1145479. -/
theorem row_148476 : ordinaryPi (FullData.A.row (148476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145479) := ⟨Elkies28.K28Z041.datum428.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148476 : Fin 149155) 1145479
    Elkies28.K28Z041.datum428.translatedRoot Elkies28.K28Z041.datum429.translatedRoot Elkies28.K28Z041.datum430.translatedRoot
    Elkies28.K28Z041.datum428.exponent Elkies28.K28Z041.datum429.exponent Elkies28.K28Z041.datum430.exponent
    Elkies28.K28Z041.datum428.root Elkies28.K28Z041.datum429.root Elkies28.K28Z041.datum430.root
    88845 88846 88847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum428 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum428 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum428 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum429 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum429 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum429 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum430 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum430 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum430 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148476) =
      [(88845, 2), (88846, 2), (88847, 2)])

/-- Fully split scalar CSR row 148477, above 1145611. -/
theorem row_148477 : ordinaryPi (FullData.A.row (148477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145611) := ⟨Elkies28.K28Z041.datum435.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148477 : Fin 149155) 1145611
    Elkies28.K28Z041.datum435.translatedRoot Elkies28.K28Z041.datum436.translatedRoot Elkies28.K28Z041.datum437.translatedRoot
    Elkies28.K28Z041.datum435.exponent Elkies28.K28Z041.datum436.exponent Elkies28.K28Z041.datum437.exponent
    Elkies28.K28Z041.datum435.root Elkies28.K28Z041.datum436.root Elkies28.K28Z041.datum437.root
    88852 88853 88854
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum435 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum435 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum435 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum436 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum436 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum436 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum437 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum437 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum437 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88854, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148477) =
      [(88852, 2), (88853, 2), (88854, 2)])

/-- Fully split scalar CSR row 148478, above 1145623. -/
theorem row_148478 : ordinaryPi (FullData.A.row (148478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145623) := ⟨Elkies28.K28Z041.datum439.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148478 : Fin 149155) 1145623
    Elkies28.K28Z041.datum439.translatedRoot Elkies28.K28Z041.datum440.translatedRoot Elkies28.K28Z041.datum441.translatedRoot
    Elkies28.K28Z041.datum439.exponent Elkies28.K28Z041.datum440.exponent Elkies28.K28Z041.datum441.exponent
    Elkies28.K28Z041.datum439.root Elkies28.K28Z041.datum440.root Elkies28.K28Z041.datum441.root
    88856 88857 88858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum439 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum439 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum439 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum440 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum440 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum440 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum441 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum441 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum441 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148478) =
      [(88856, 2), (88857, 2), (88858, 2)])

/-- Fully split scalar CSR row 148479, above 1145743. -/
theorem row_148479 : ordinaryPi (FullData.A.row (148479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145743) := ⟨Elkies28.K28Z041.datum445.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148479 : Fin 149155) 1145743
    Elkies28.K28Z041.datum445.translatedRoot Elkies28.K28Z041.datum446.translatedRoot Elkies28.K28Z041.datum447.translatedRoot
    Elkies28.K28Z041.datum445.exponent Elkies28.K28Z041.datum446.exponent Elkies28.K28Z041.datum447.exponent
    Elkies28.K28Z041.datum445.root Elkies28.K28Z041.datum446.root Elkies28.K28Z041.datum447.root
    88862 88863 88864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum445 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum445 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum445 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum446 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum446 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum446 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum447 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum447 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum447 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148479) =
      [(88862, 2), (88863, 2), (88864, 2)])

/-- Fully split scalar CSR row 148480, above 1145803. -/
theorem row_148480 : ordinaryPi (FullData.A.row (148480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145803) := ⟨Elkies28.K28Z041.datum452.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148480 : Fin 149155) 1145803
    Elkies28.K28Z041.datum452.translatedRoot Elkies28.K28Z041.datum453.translatedRoot Elkies28.K28Z041.datum454.translatedRoot
    Elkies28.K28Z041.datum452.exponent Elkies28.K28Z041.datum453.exponent Elkies28.K28Z041.datum454.exponent
    Elkies28.K28Z041.datum452.root Elkies28.K28Z041.datum453.root Elkies28.K28Z041.datum454.root
    88869 88870 88871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum452 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum452 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum452 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum453 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum453 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum453 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum454 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum454 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum454 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148480) =
      [(88869, 2), (88870, 2), (88871, 2)])

/-- Fully split scalar CSR row 148481, above 1145899. -/
theorem row_148481 : ordinaryPi (FullData.A.row (148481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145899) := ⟨Elkies28.K28Z041.datum459.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148481 : Fin 149155) 1145899
    Elkies28.K28Z041.datum459.translatedRoot Elkies28.K28Z041.datum460.translatedRoot Elkies28.K28Z041.datum461.translatedRoot
    Elkies28.K28Z041.datum459.exponent Elkies28.K28Z041.datum460.exponent Elkies28.K28Z041.datum461.exponent
    Elkies28.K28Z041.datum459.root Elkies28.K28Z041.datum460.root Elkies28.K28Z041.datum461.root
    88876 88877 88878
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum459 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum459 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum459 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum460 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum460 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum460 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum461 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum461 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum461 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88878, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148481) =
      [(88876, 2), (88877, 2), (88878, 2)])

/-- Fully split scalar CSR row 148482, above 1145983. -/
theorem row_148482 : ordinaryPi (FullData.A.row (148482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1145983) := ⟨Elkies28.K28Z041.datum463.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148482 : Fin 149155) 1145983
    Elkies28.K28Z041.datum463.translatedRoot Elkies28.K28Z041.datum464.translatedRoot Elkies28.K28Z041.datum465.translatedRoot
    Elkies28.K28Z041.datum463.exponent Elkies28.K28Z041.datum464.exponent Elkies28.K28Z041.datum465.exponent
    Elkies28.K28Z041.datum463.root Elkies28.K28Z041.datum464.root Elkies28.K28Z041.datum465.root
    88880 88881 88882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum463 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum463 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum463 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum464 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum464 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum464 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum465 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum465 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum465 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148482) =
      [(88880, 2), (88881, 2), (88882, 2)])

/-- Fully split scalar CSR row 148483, above 1146071. -/
theorem row_148483 : ordinaryPi (FullData.A.row (148483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1146071) := ⟨Elkies28.K28Z041.datum469.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148483 : Fin 149155) 1146071
    Elkies28.K28Z041.datum469.translatedRoot Elkies28.K28Z041.datum470.translatedRoot Elkies28.K28Z041.datum471.translatedRoot
    Elkies28.K28Z041.datum469.exponent Elkies28.K28Z041.datum470.exponent Elkies28.K28Z041.datum471.exponent
    Elkies28.K28Z041.datum469.root Elkies28.K28Z041.datum470.root Elkies28.K28Z041.datum471.root
    88886 88887 88888
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum469 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum469 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum469 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum470 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum470 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum470 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum471 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum471 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum471 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88888, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148483) =
      [(88886, 2), (88887, 2), (88888, 2)])

/-- Fully split scalar CSR row 148484, above 1146323. -/
theorem row_148484 : ordinaryPi (FullData.A.row (148484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1146323) := ⟨Elkies28.K28Z041.datum478.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148484 : Fin 149155) 1146323
    Elkies28.K28Z041.datum478.translatedRoot Elkies28.K28Z041.datum479.translatedRoot Elkies28.K28Z041.datum480.translatedRoot
    Elkies28.K28Z041.datum478.exponent Elkies28.K28Z041.datum479.exponent Elkies28.K28Z041.datum480.exponent
    Elkies28.K28Z041.datum478.root Elkies28.K28Z041.datum479.root Elkies28.K28Z041.datum480.root
    88895 88896 88897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum478 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum478 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum478 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum479 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum479 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum479 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum480 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum480 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum480 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148484) =
      [(88895, 2), (88896, 2), (88897, 2)])

/-- Fully split scalar CSR row 148485, above 1146391. -/
theorem row_148485 : ordinaryPi (FullData.A.row (148485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1146391) := ⟨Elkies28.K28Z041.datum484.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148485 : Fin 149155) 1146391
    Elkies28.K28Z041.datum484.translatedRoot Elkies28.K28Z041.datum485.translatedRoot Elkies28.K28Z041.datum486.translatedRoot
    Elkies28.K28Z041.datum484.exponent Elkies28.K28Z041.datum485.exponent Elkies28.K28Z041.datum486.exponent
    Elkies28.K28Z041.datum484.root Elkies28.K28Z041.datum485.root Elkies28.K28Z041.datum486.root
    88901 88902 88903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum484 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum484 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum484 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum485 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum485 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum485 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum486 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum486 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum486 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148485) =
      [(88901, 2), (88902, 2), (88903, 2)])

/-- Fully split scalar CSR row 148486, above 1146413. -/
theorem row_148486 : ordinaryPi (FullData.A.row (148486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1146413) := ⟨Elkies28.K28Z041.datum488.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148486 : Fin 149155) 1146413
    Elkies28.K28Z041.datum488.translatedRoot Elkies28.K28Z041.datum489.translatedRoot Elkies28.K28Z041.datum490.translatedRoot
    Elkies28.K28Z041.datum488.exponent Elkies28.K28Z041.datum489.exponent Elkies28.K28Z041.datum490.exponent
    Elkies28.K28Z041.datum488.root Elkies28.K28Z041.datum489.root Elkies28.K28Z041.datum490.root
    88905 88906 88907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum488 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum488 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum488 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum489 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum489 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum489 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum490 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum490 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum490 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148486) =
      [(88905, 2), (88906, 2), (88907, 2)])

/-- Fully split scalar CSR row 148487, above 1146829. -/
theorem row_148487 : ordinaryPi (FullData.A.row (148487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1146829) := ⟨Elkies28.K28Z041.datum511.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148487 : Fin 149155) 1146829
    Elkies28.K28Z041.datum511.translatedRoot Elkies28.K28Z041.datum512.translatedRoot Elkies28.K28Z041.datum513.translatedRoot
    Elkies28.K28Z041.datum511.exponent Elkies28.K28Z041.datum512.exponent Elkies28.K28Z041.datum513.exponent
    Elkies28.K28Z041.datum511.root Elkies28.K28Z041.datum512.root Elkies28.K28Z041.datum513.root
    88928 88929 88930
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum511 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum511 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum511 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum512 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum512 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum512 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum513 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum513 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum513 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88930, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148487) =
      [(88928, 2), (88929, 2), (88930, 2)])

/-- Fully split scalar CSR row 148488, above 1146857. -/
theorem row_148488 : ordinaryPi (FullData.A.row (148488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1146857) := ⟨Elkies28.K28Z041.datum516.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148488 : Fin 149155) 1146857
    Elkies28.K28Z041.datum516.translatedRoot Elkies28.K28Z041.datum517.translatedRoot Elkies28.K28Z041.datum518.translatedRoot
    Elkies28.K28Z041.datum516.exponent Elkies28.K28Z041.datum517.exponent Elkies28.K28Z041.datum518.exponent
    Elkies28.K28Z041.datum516.root Elkies28.K28Z041.datum517.root Elkies28.K28Z041.datum518.root
    88933 88934 88935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum516 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum516 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum516 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum517 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum517 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum517 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum518 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum518 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum518 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148488) =
      [(88933, 2), (88934, 2), (88935, 2)])

/-- Fully split scalar CSR row 148489, above 1146931. -/
theorem row_148489 : ordinaryPi (FullData.A.row (148489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1146931) := ⟨Elkies28.K28Z041.datum522.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148489 : Fin 149155) 1146931
    Elkies28.K28Z041.datum522.translatedRoot Elkies28.K28Z041.datum523.translatedRoot Elkies28.K28Z041.datum524.translatedRoot
    Elkies28.K28Z041.datum522.exponent Elkies28.K28Z041.datum523.exponent Elkies28.K28Z041.datum524.exponent
    Elkies28.K28Z041.datum522.root Elkies28.K28Z041.datum523.root Elkies28.K28Z041.datum524.root
    88939 88940 88941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum522 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum522 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum522 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum523 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum523 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum523 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum524 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum524 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum524 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148489) =
      [(88939, 2), (88940, 2), (88941, 2)])

/-- Fully split scalar CSR row 148490, above 1146947. -/
theorem row_148490 : ordinaryPi (FullData.A.row (148490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1146947) := ⟨Elkies28.K28Z041.datum525.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148490 : Fin 149155) 1146947
    Elkies28.K28Z041.datum525.translatedRoot Elkies28.K28Z041.datum526.translatedRoot Elkies28.K28Z041.datum527.translatedRoot
    Elkies28.K28Z041.datum525.exponent Elkies28.K28Z041.datum526.exponent Elkies28.K28Z041.datum527.exponent
    Elkies28.K28Z041.datum525.root Elkies28.K28Z041.datum526.root Elkies28.K28Z041.datum527.root
    88942 88943 88944
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum525 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum525 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum525 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum526 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum526 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum526 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum526 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum526 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum527 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum527 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum527 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88944, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148490) =
      [(88942, 2), (88943, 2), (88944, 2)])

/-- Fully split scalar CSR row 148491, above 1147039. -/
theorem row_148491 : ordinaryPi (FullData.A.row (148491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147039) := ⟨Elkies28.K28Z041.datum531.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148491 : Fin 149155) 1147039
    Elkies28.K28Z041.datum531.translatedRoot Elkies28.K28Z041.datum532.translatedRoot Elkies28.K28Z041.datum533.translatedRoot
    Elkies28.K28Z041.datum531.exponent Elkies28.K28Z041.datum532.exponent Elkies28.K28Z041.datum533.exponent
    Elkies28.K28Z041.datum531.root Elkies28.K28Z041.datum532.root Elkies28.K28Z041.datum533.root
    88948 88949 88950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum531 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum531 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum531 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum532 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum532 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum532 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum533 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum533 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum533 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148491) =
      [(88948, 2), (88949, 2), (88950, 2)])

/-- Fully split scalar CSR row 148492, above 1147117. -/
theorem row_148492 : ordinaryPi (FullData.A.row (148492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147117) := ⟨Elkies28.K28Z041.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148492 : Fin 149155) 1147117
    Elkies28.K28Z041.datum537.translatedRoot Elkies28.K28Z041.datum538.translatedRoot Elkies28.K28Z041.datum539.translatedRoot
    Elkies28.K28Z041.datum537.exponent Elkies28.K28Z041.datum538.exponent Elkies28.K28Z041.datum539.exponent
    Elkies28.K28Z041.datum537.root Elkies28.K28Z041.datum538.root Elkies28.K28Z041.datum539.root
    88954 88955 88956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum537 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum537 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum537 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum538 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum538 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum538 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum539 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum539 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum539 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148492) =
      [(88954, 2), (88955, 2), (88956, 2)])

/-- Fully split scalar CSR row 148493, above 1147169. -/
theorem row_148493 : ordinaryPi (FullData.A.row (148493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147169) := ⟨Elkies28.K28Z041.datum542.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148493 : Fin 149155) 1147169
    Elkies28.K28Z041.datum542.translatedRoot Elkies28.K28Z041.datum543.translatedRoot Elkies28.K28Z041.datum544.translatedRoot
    Elkies28.K28Z041.datum542.exponent Elkies28.K28Z041.datum543.exponent Elkies28.K28Z041.datum544.exponent
    Elkies28.K28Z041.datum542.root Elkies28.K28Z041.datum543.root Elkies28.K28Z041.datum544.root
    88959 88960 88961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum542 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum542 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum542 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum543 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum543 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum543 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum544 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum544 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum544 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148493) =
      [(88959, 2), (88960, 2), (88961, 2)])

/-- Fully split scalar CSR row 148494, above 1147249. -/
theorem row_148494 : ordinaryPi (FullData.A.row (148494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147249) := ⟨Elkies28.K28Z041.datum551.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148494 : Fin 149155) 1147249
    Elkies28.K28Z041.datum551.translatedRoot Elkies28.K28Z041.datum552.translatedRoot Elkies28.K28Z041.datum553.translatedRoot
    Elkies28.K28Z041.datum551.exponent Elkies28.K28Z041.datum552.exponent Elkies28.K28Z041.datum553.exponent
    Elkies28.K28Z041.datum551.root Elkies28.K28Z041.datum552.root Elkies28.K28Z041.datum553.root
    88968 88969 88970
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum551 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum551 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum551 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum552 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum552 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum552 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum553 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum553 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum553 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88970, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148494) =
      [(88968, 2), (88969, 2), (88970, 2)])

/-- Fully split scalar CSR row 148495, above 1147301. -/
theorem row_148495 : ordinaryPi (FullData.A.row (148495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147301) := ⟨Elkies28.K28Z041.datum556.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148495 : Fin 149155) 1147301
    Elkies28.K28Z041.datum556.translatedRoot Elkies28.K28Z041.datum557.translatedRoot Elkies28.K28Z041.datum558.translatedRoot
    Elkies28.K28Z041.datum556.exponent Elkies28.K28Z041.datum557.exponent Elkies28.K28Z041.datum558.exponent
    Elkies28.K28Z041.datum556.root Elkies28.K28Z041.datum557.root Elkies28.K28Z041.datum558.root
    88973 88974 88975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum556 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum556 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum556 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum557 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum557 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum557 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum558 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum558 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum558 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148495) =
      [(88973, 2), (88974, 2), (88975, 2)])

/-- Fully split scalar CSR row 148496, above 1147339. -/
theorem row_148496 : ordinaryPi (FullData.A.row (148496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147339) := ⟨Elkies28.K28Z041.datum559.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148496 : Fin 149155) 1147339
    Elkies28.K28Z041.datum559.translatedRoot Elkies28.K28Z041.datum560.translatedRoot Elkies28.K28Z041.datum561.translatedRoot
    Elkies28.K28Z041.datum559.exponent Elkies28.K28Z041.datum560.exponent Elkies28.K28Z041.datum561.exponent
    Elkies28.K28Z041.datum559.root Elkies28.K28Z041.datum560.root Elkies28.K28Z041.datum561.root
    88976 88977 88978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum559 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum559 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum559 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum560 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum560 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum560 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum561 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum561 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum561 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148496) =
      [(88976, 2), (88977, 2), (88978, 2)])

/-- Fully split scalar CSR row 148497, above 1147351. -/
theorem row_148497 : ordinaryPi (FullData.A.row (148497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147351) := ⟨Elkies28.K28Z041.datum562.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148497 : Fin 149155) 1147351
    Elkies28.K28Z041.datum562.translatedRoot Elkies28.K28Z041.datum563.translatedRoot Elkies28.K28Z041.datum564.translatedRoot
    Elkies28.K28Z041.datum562.exponent Elkies28.K28Z041.datum563.exponent Elkies28.K28Z041.datum564.exponent
    Elkies28.K28Z041.datum562.root Elkies28.K28Z041.datum563.root Elkies28.K28Z041.datum564.root
    88979 88980 88981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum562 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum562 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum562 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum563 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum563 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum563 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum564 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum564 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum564 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148497) =
      [(88979, 2), (88980, 2), (88981, 2)])

/-- Fully split scalar CSR row 148498, above 1147621. -/
theorem row_148498 : ordinaryPi (FullData.A.row (148498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147621) := ⟨Elkies28.K28Z041.datum574.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148498 : Fin 149155) 1147621
    Elkies28.K28Z041.datum574.translatedRoot Elkies28.K28Z041.datum575.translatedRoot Elkies28.K28Z041.datum576.translatedRoot
    Elkies28.K28Z041.datum574.exponent Elkies28.K28Z041.datum575.exponent Elkies28.K28Z041.datum576.exponent
    Elkies28.K28Z041.datum574.root Elkies28.K28Z041.datum575.root Elkies28.K28Z041.datum576.root
    88991 88992 88993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum574 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum574 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum574 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum575 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum575 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum575 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum576 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum576 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum576 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148498) =
      [(88991, 2), (88992, 2), (88993, 2)])

/-- Fully split scalar CSR row 148499, above 1147637. -/
theorem row_148499 : ordinaryPi (FullData.A.row (148499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147637) := ⟨Elkies28.K28Z041.datum577.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148499 : Fin 149155) 1147637
    Elkies28.K28Z041.datum577.translatedRoot Elkies28.K28Z041.datum578.translatedRoot Elkies28.K28Z041.datum579.translatedRoot
    Elkies28.K28Z041.datum577.exponent Elkies28.K28Z041.datum578.exponent Elkies28.K28Z041.datum579.exponent
    Elkies28.K28Z041.datum577.root Elkies28.K28Z041.datum578.root Elkies28.K28Z041.datum579.root
    88994 88995 88996
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum577 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum577 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum577 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum578 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum578 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum578 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum579 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum579 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum579 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88996, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148499) =
      [(88994, 2), (88995, 2), (88996, 2)])

/-- Fully split scalar CSR row 148500, above 1147669. -/
theorem row_148500 : ordinaryPi (FullData.A.row (148500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147669) := ⟨Elkies28.K28Z041.datum581.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148500 : Fin 149155) 1147669
    Elkies28.K28Z041.datum581.translatedRoot Elkies28.K28Z041.datum582.translatedRoot Elkies28.K28Z041.datum583.translatedRoot
    Elkies28.K28Z041.datum581.exponent Elkies28.K28Z041.datum582.exponent Elkies28.K28Z041.datum583.exponent
    Elkies28.K28Z041.datum581.root Elkies28.K28Z041.datum582.root Elkies28.K28Z041.datum583.root
    88998 88999 89000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum581 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum581 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum581 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum582 ∈ Elkies28.K28C444.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum582 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum582 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨88999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum583 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum583 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum583 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148500) =
      [(88998, 2), (88999, 2), (89000, 2)])

/-- Fully split scalar CSR row 148501, above 1147711. -/
theorem row_148501 : ordinaryPi (FullData.A.row (148501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147711) := ⟨Elkies28.K28Z041.datum585.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148501 : Fin 149155) 1147711
    Elkies28.K28Z041.datum585.translatedRoot Elkies28.K28Z041.datum586.translatedRoot Elkies28.K28Z041.datum587.translatedRoot
    Elkies28.K28Z041.datum585.exponent Elkies28.K28Z041.datum586.exponent Elkies28.K28Z041.datum587.exponent
    Elkies28.K28Z041.datum585.root Elkies28.K28Z041.datum586.root Elkies28.K28Z041.datum587.root
    89002 89003 89004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum585 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum585 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum585 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum586 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum586 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum586 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum587 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum587 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum587 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148501) =
      [(89002, 2), (89003, 2), (89004, 2)])

/-- Fully split scalar CSR row 148502, above 1147889. -/
theorem row_148502 : ordinaryPi (FullData.A.row (148502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147889) := ⟨Elkies28.K28Z041.datum594.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148502 : Fin 149155) 1147889
    Elkies28.K28Z041.datum594.translatedRoot Elkies28.K28Z041.datum595.translatedRoot Elkies28.K28Z041.datum596.translatedRoot
    Elkies28.K28Z041.datum594.exponent Elkies28.K28Z041.datum595.exponent Elkies28.K28Z041.datum596.exponent
    Elkies28.K28Z041.datum594.root Elkies28.K28Z041.datum595.root Elkies28.K28Z041.datum596.root
    89011 89012 89013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum594 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum594 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum594 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum595 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum595 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum595 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum596 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum596 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum596 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148502) =
      [(89011, 2), (89012, 2), (89013, 2)])

/-- Fully split scalar CSR row 148503, above 1147903. -/
theorem row_148503 : ordinaryPi (FullData.A.row (148503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147903) := ⟨Elkies28.K28Z041.datum598.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148503 : Fin 149155) 1147903
    Elkies28.K28Z041.datum598.translatedRoot Elkies28.K28Z041.datum599.translatedRoot Elkies28.K28Z041.datum600.translatedRoot
    Elkies28.K28Z041.datum598.exponent Elkies28.K28Z041.datum599.exponent Elkies28.K28Z041.datum600.exponent
    Elkies28.K28Z041.datum598.root Elkies28.K28Z041.datum599.root Elkies28.K28Z041.datum600.root
    89015 89016 89017
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum598 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum598 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum598 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum599 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum599 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum599 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum600 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum600 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum600 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89017, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148503) =
      [(89015, 2), (89016, 2), (89017, 2)])

/-- Fully split scalar CSR row 148504, above 1147921. -/
theorem row_148504 : ordinaryPi (FullData.A.row (148504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1147921) := ⟨Elkies28.K28Z041.datum601.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148504 : Fin 149155) 1147921
    Elkies28.K28Z041.datum601.translatedRoot Elkies28.K28Z041.datum602.translatedRoot Elkies28.K28Z041.datum603.translatedRoot
    Elkies28.K28Z041.datum601.exponent Elkies28.K28Z041.datum602.exponent Elkies28.K28Z041.datum603.exponent
    Elkies28.K28Z041.datum601.root Elkies28.K28Z041.datum602.root Elkies28.K28Z041.datum603.root
    89018 89019 89020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum601 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum601 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum601 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum602 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum602 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum602 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum603 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum603 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum603 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148504) =
      [(89018, 2), (89019, 2), (89020, 2)])

/-- Fully split scalar CSR row 148505, above 1148029. -/
theorem row_148505 : ordinaryPi (FullData.A.row (148505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1148029) := ⟨Elkies28.K28Z041.datum609.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148505 : Fin 149155) 1148029
    Elkies28.K28Z041.datum609.translatedRoot Elkies28.K28Z041.datum610.translatedRoot Elkies28.K28Z041.datum611.translatedRoot
    Elkies28.K28Z041.datum609.exponent Elkies28.K28Z041.datum610.exponent Elkies28.K28Z041.datum611.exponent
    Elkies28.K28Z041.datum609.root Elkies28.K28Z041.datum610.root Elkies28.K28Z041.datum611.root
    89026 89027 89028
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum609 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum609 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum609 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum610 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum610 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum610 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum611 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum611 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum611 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89028, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148505) =
      [(89026, 2), (89027, 2), (89028, 2)])

/-- Fully split scalar CSR row 148506, above 1148047. -/
theorem row_148506 : ordinaryPi (FullData.A.row (148506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1148047) := ⟨Elkies28.K28Z041.datum613.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148506 : Fin 149155) 1148047
    Elkies28.K28Z041.datum613.translatedRoot Elkies28.K28Z041.datum614.translatedRoot Elkies28.K28Z041.datum615.translatedRoot
    Elkies28.K28Z041.datum613.exponent Elkies28.K28Z041.datum614.exponent Elkies28.K28Z041.datum615.exponent
    Elkies28.K28Z041.datum613.root Elkies28.K28Z041.datum614.root Elkies28.K28Z041.datum615.root
    89030 89031 89032
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum613 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum613 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum613 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum613 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum613 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum614 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum614 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum614 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum615 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum615 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum615 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89032, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148506) =
      [(89030, 2), (89031, 2), (89032, 2)])

/-- Fully split scalar CSR row 148507, above 1148087. -/
theorem row_148507 : ordinaryPi (FullData.A.row (148507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1148087) := ⟨Elkies28.K28Z041.datum616.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148507 : Fin 149155) 1148087
    Elkies28.K28Z041.datum616.translatedRoot Elkies28.K28Z041.datum617.translatedRoot Elkies28.K28Z041.datum618.translatedRoot
    Elkies28.K28Z041.datum616.exponent Elkies28.K28Z041.datum617.exponent Elkies28.K28Z041.datum618.exponent
    Elkies28.K28Z041.datum616.root Elkies28.K28Z041.datum617.root Elkies28.K28Z041.datum618.root
    89033 89034 89035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum616 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum616 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum616 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum617 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum617 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum617 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum618 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum618 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum618 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148507) =
      [(89033, 2), (89034, 2), (89035, 2)])

/-- Fully split scalar CSR row 148508, above 1148111. -/
theorem row_148508 : ordinaryPi (FullData.A.row (148508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1148111) := ⟨Elkies28.K28Z041.datum621.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148508 : Fin 149155) 1148111
    Elkies28.K28Z041.datum621.translatedRoot Elkies28.K28Z041.datum622.translatedRoot Elkies28.K28Z041.datum623.translatedRoot
    Elkies28.K28Z041.datum621.exponent Elkies28.K28Z041.datum622.exponent Elkies28.K28Z041.datum623.exponent
    Elkies28.K28Z041.datum621.root Elkies28.K28Z041.datum622.root Elkies28.K28Z041.datum623.root
    89038 89039 89040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum621 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum621 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum621 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum622 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum622 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum622 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum623 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum623 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum623 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148508) =
      [(89038, 2), (89039, 2), (89040, 2)])

/-- Fully split scalar CSR row 148509, above 1148219. -/
theorem row_148509 : ordinaryPi (FullData.A.row (148509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1148219) := ⟨Elkies28.K28Z041.datum624.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148509 : Fin 149155) 1148219
    Elkies28.K28Z041.datum624.translatedRoot Elkies28.K28Z041.datum625.translatedRoot Elkies28.K28Z041.datum626.translatedRoot
    Elkies28.K28Z041.datum624.exponent Elkies28.K28Z041.datum625.exponent Elkies28.K28Z041.datum626.exponent
    Elkies28.K28Z041.datum624.root Elkies28.K28Z041.datum625.root Elkies28.K28Z041.datum626.root
    89041 89042 89043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum624 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum624 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum624 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum625 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum625 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum625 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum626 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum626 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum626 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148509) =
      [(89041, 2), (89042, 2), (89043, 2)])

/-- Fully split scalar CSR row 148510, above 1148261. -/
theorem row_148510 : ordinaryPi (FullData.A.row (148510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1148261) := ⟨Elkies28.K28Z041.datum627.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148510 : Fin 149155) 1148261
    Elkies28.K28Z041.datum627.translatedRoot Elkies28.K28Z041.datum628.translatedRoot Elkies28.K28Z041.datum629.translatedRoot
    Elkies28.K28Z041.datum627.exponent Elkies28.K28Z041.datum628.exponent Elkies28.K28Z041.datum629.exponent
    Elkies28.K28Z041.datum627.root Elkies28.K28Z041.datum628.root Elkies28.K28Z041.datum629.root
    89044 89045 89046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum627 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum627 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum627 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum628 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum628 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum628 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum629 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum629 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum629 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148510) =
      [(89044, 2), (89045, 2), (89046, 2)])

/-- Fully split scalar CSR row 148511, above 1148453. -/
theorem row_148511 : ordinaryPi (FullData.A.row (148511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1148453) := ⟨Elkies28.K28Z041.datum634.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148511 : Fin 149155) 1148453
    Elkies28.K28Z041.datum634.translatedRoot Elkies28.K28Z041.datum635.translatedRoot Elkies28.K28Z041.datum636.translatedRoot
    Elkies28.K28Z041.datum634.exponent Elkies28.K28Z041.datum635.exponent Elkies28.K28Z041.datum636.exponent
    Elkies28.K28Z041.datum634.root Elkies28.K28Z041.datum635.root Elkies28.K28Z041.datum636.root
    89051 89052 89053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum634 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum634 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum634 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum635 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum635 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum635 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum636 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum636 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum636 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148511) =
      [(89051, 2), (89052, 2), (89053, 2)])

/-- Fully split scalar CSR row 148512, above 1148933. -/
theorem row_148512 : ordinaryPi (FullData.A.row (148512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1148933) := ⟨Elkies28.K28Z041.datum653.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148512 : Fin 149155) 1148933
    Elkies28.K28Z041.datum653.translatedRoot Elkies28.K28Z041.datum654.translatedRoot Elkies28.K28Z041.datum655.translatedRoot
    Elkies28.K28Z041.datum653.exponent Elkies28.K28Z041.datum654.exponent Elkies28.K28Z041.datum655.exponent
    Elkies28.K28Z041.datum653.root Elkies28.K28Z041.datum654.root Elkies28.K28Z041.datum655.root
    89070 89071 89072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum653 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum653 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum653 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum654 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum654 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum654 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum655 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum655 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum655 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148512) =
      [(89070, 2), (89071, 2), (89072, 2)])

/-- Fully split scalar CSR row 148513, above 1148941. -/
theorem row_148513 : ordinaryPi (FullData.A.row (148513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1148941) := ⟨Elkies28.K28Z041.datum656.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148513 : Fin 149155) 1148941
    Elkies28.K28Z041.datum656.translatedRoot Elkies28.K28Z041.datum657.translatedRoot Elkies28.K28Z041.datum658.translatedRoot
    Elkies28.K28Z041.datum656.exponent Elkies28.K28Z041.datum657.exponent Elkies28.K28Z041.datum658.exponent
    Elkies28.K28Z041.datum656.root Elkies28.K28Z041.datum657.root Elkies28.K28Z041.datum658.root
    89073 89074 89075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum656 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum656 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum656 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum657 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum657 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum657 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum658 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum658 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum658 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148513) =
      [(89073, 2), (89074, 2), (89075, 2)])

/-- Fully split scalar CSR row 148514, above 1148977. -/
theorem row_148514 : ordinaryPi (FullData.A.row (148514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1148977) := ⟨Elkies28.K28Z041.datum662.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148514 : Fin 149155) 1148977
    Elkies28.K28Z041.datum662.translatedRoot Elkies28.K28Z041.datum663.translatedRoot Elkies28.K28Z041.datum664.translatedRoot
    Elkies28.K28Z041.datum662.exponent Elkies28.K28Z041.datum663.exponent Elkies28.K28Z041.datum664.exponent
    Elkies28.K28Z041.datum662.root Elkies28.K28Z041.datum663.root Elkies28.K28Z041.datum664.root
    89079 89080 89081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum662 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum662 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum662 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum663 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum663 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum663 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum664 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum664 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum664 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148514) =
      [(89079, 2), (89080, 2), (89081, 2)])

/-- Fully split scalar CSR row 148515, above 1149053. -/
theorem row_148515 : ordinaryPi (FullData.A.row (148515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149053) := ⟨Elkies28.K28Z041.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148515 : Fin 149155) 1149053
    Elkies28.K28Z041.datum668.translatedRoot Elkies28.K28Z041.datum669.translatedRoot Elkies28.K28Z041.datum670.translatedRoot
    Elkies28.K28Z041.datum668.exponent Elkies28.K28Z041.datum669.exponent Elkies28.K28Z041.datum670.exponent
    Elkies28.K28Z041.datum668.root Elkies28.K28Z041.datum669.root Elkies28.K28Z041.datum670.root
    89085 89086 89087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum668 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum668 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum668 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum669 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum669 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum669 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum670 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum670 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum670 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148515) =
      [(89085, 2), (89086, 2), (89087, 2)])

/-- Fully split scalar CSR row 148516, above 1149059. -/
theorem row_148516 : ordinaryPi (FullData.A.row (148516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149059) := ⟨Elkies28.K28Z041.datum671.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148516 : Fin 149155) 1149059
    Elkies28.K28Z041.datum671.translatedRoot Elkies28.K28Z041.datum672.translatedRoot Elkies28.K28Z041.datum673.translatedRoot
    Elkies28.K28Z041.datum671.exponent Elkies28.K28Z041.datum672.exponent Elkies28.K28Z041.datum673.exponent
    Elkies28.K28Z041.datum671.root Elkies28.K28Z041.datum672.root Elkies28.K28Z041.datum673.root
    89088 89089 89090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum671 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum671 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum671 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum672 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum672 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum672 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum673 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum673 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum673 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148516) =
      [(89088, 2), (89089, 2), (89090, 2)])

/-- Fully split scalar CSR row 148517, above 1149061. -/
theorem row_148517 : ordinaryPi (FullData.A.row (148517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149061) := ⟨Elkies28.K28Z041.datum674.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148517 : Fin 149155) 1149061
    Elkies28.K28Z041.datum674.translatedRoot Elkies28.K28Z041.datum675.translatedRoot Elkies28.K28Z041.datum676.translatedRoot
    Elkies28.K28Z041.datum674.exponent Elkies28.K28Z041.datum675.exponent Elkies28.K28Z041.datum676.exponent
    Elkies28.K28Z041.datum674.root Elkies28.K28Z041.datum675.root Elkies28.K28Z041.datum676.root
    89091 89092 89093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum674 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum674 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum674 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum675 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum675 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum675 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum676 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum676 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum676 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148517) =
      [(89091, 2), (89092, 2), (89093, 2)])

/-- Fully split scalar CSR row 148518, above 1149131. -/
theorem row_148518 : ordinaryPi (FullData.A.row (148518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149131) := ⟨Elkies28.K28Z041.datum677.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148518 : Fin 149155) 1149131
    Elkies28.K28Z041.datum677.translatedRoot Elkies28.K28Z041.datum678.translatedRoot Elkies28.K28Z041.datum679.translatedRoot
    Elkies28.K28Z041.datum677.exponent Elkies28.K28Z041.datum678.exponent Elkies28.K28Z041.datum679.exponent
    Elkies28.K28Z041.datum677.root Elkies28.K28Z041.datum678.root Elkies28.K28Z041.datum679.root
    89094 89095 89096
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum677 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum677 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum677 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum678 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum678 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum678 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum679 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum679 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum679 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89096, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148518) =
      [(89094, 2), (89095, 2), (89096, 2)])

/-- Fully split scalar CSR row 148519, above 1149191. -/
theorem row_148519 : ordinaryPi (FullData.A.row (148519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149191) := ⟨Elkies28.K28Z041.datum683.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148519 : Fin 149155) 1149191
    Elkies28.K28Z041.datum683.translatedRoot Elkies28.K28Z041.datum684.translatedRoot Elkies28.K28Z041.datum685.translatedRoot
    Elkies28.K28Z041.datum683.exponent Elkies28.K28Z041.datum684.exponent Elkies28.K28Z041.datum685.exponent
    Elkies28.K28Z041.datum683.root Elkies28.K28Z041.datum684.root Elkies28.K28Z041.datum685.root
    89100 89101 89102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum683 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum683 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum683 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum684 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum684 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum684 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum685 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum685 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum685 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148519) =
      [(89100, 2), (89101, 2), (89102, 2)])

/-- Fully split scalar CSR row 148520, above 1149209. -/
theorem row_148520 : ordinaryPi (FullData.A.row (148520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149209) := ⟨Elkies28.K28Z041.datum687.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148520 : Fin 149155) 1149209
    Elkies28.K28Z041.datum687.translatedRoot Elkies28.K28Z041.datum688.translatedRoot Elkies28.K28Z041.datum689.translatedRoot
    Elkies28.K28Z041.datum687.exponent Elkies28.K28Z041.datum688.exponent Elkies28.K28Z041.datum689.exponent
    Elkies28.K28Z041.datum687.root Elkies28.K28Z041.datum688.root Elkies28.K28Z041.datum689.root
    89104 89105 89106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum687 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum687 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum687 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum688 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum688 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum688 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum689 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum689 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum689 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148520) =
      [(89104, 2), (89105, 2), (89106, 2)])

/-- Fully split scalar CSR row 148521, above 1149259. -/
theorem row_148521 : ordinaryPi (FullData.A.row (148521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149259) := ⟨Elkies28.K28Z041.datum691.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148521 : Fin 149155) 1149259
    Elkies28.K28Z041.datum691.translatedRoot Elkies28.K28Z041.datum692.translatedRoot Elkies28.K28Z041.datum693.translatedRoot
    Elkies28.K28Z041.datum691.exponent Elkies28.K28Z041.datum692.exponent Elkies28.K28Z041.datum693.exponent
    Elkies28.K28Z041.datum691.root Elkies28.K28Z041.datum692.root Elkies28.K28Z041.datum693.root
    89108 89109 89110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum691 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum691 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum691 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum692 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum692 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum692 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum693 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum693 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum693 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148521) =
      [(89108, 2), (89109, 2), (89110, 2)])

/-- Fully split scalar CSR row 148522, above 1149341. -/
theorem row_148522 : ordinaryPi (FullData.A.row (148522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149341) := ⟨Elkies28.K28Z041.datum695.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148522 : Fin 149155) 1149341
    Elkies28.K28Z041.datum695.translatedRoot Elkies28.K28Z041.datum696.translatedRoot Elkies28.K28Z041.datum697.translatedRoot
    Elkies28.K28Z041.datum695.exponent Elkies28.K28Z041.datum696.exponent Elkies28.K28Z041.datum697.exponent
    Elkies28.K28Z041.datum695.root Elkies28.K28Z041.datum696.root Elkies28.K28Z041.datum697.root
    89112 89113 89114
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum695 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum695 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum695 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum696 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum696 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum696 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum697 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum697 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum697 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89114, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148522) =
      [(89112, 2), (89113, 2), (89114, 2)])

/-- Fully split scalar CSR row 148523, above 1149361. -/
theorem row_148523 : ordinaryPi (FullData.A.row (148523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149361) := ⟨Elkies28.K28Z041.datum699.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148523 : Fin 149155) 1149361
    Elkies28.K28Z041.datum699.translatedRoot Elkies28.K28Z041.datum700.translatedRoot Elkies28.K28Z041.datum701.translatedRoot
    Elkies28.K28Z041.datum699.exponent Elkies28.K28Z041.datum700.exponent Elkies28.K28Z041.datum701.exponent
    Elkies28.K28Z041.datum699.root Elkies28.K28Z041.datum700.root Elkies28.K28Z041.datum701.root
    89116 89117 89118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum699 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum699 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum699 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum700 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum700 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum700 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum701 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum701 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum701 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148523) =
      [(89116, 2), (89117, 2), (89118, 2)])

/-- Fully split scalar CSR row 148524, above 1149403. -/
theorem row_148524 : ordinaryPi (FullData.A.row (148524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149403) := ⟨Elkies28.K28Z041.datum703.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148524 : Fin 149155) 1149403
    Elkies28.K28Z041.datum703.translatedRoot Elkies28.K28Z041.datum704.translatedRoot Elkies28.K28Z041.datum705.translatedRoot
    Elkies28.K28Z041.datum703.exponent Elkies28.K28Z041.datum704.exponent Elkies28.K28Z041.datum705.exponent
    Elkies28.K28Z041.datum703.root Elkies28.K28Z041.datum704.root Elkies28.K28Z041.datum705.root
    89120 89121 89122
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum703 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum703 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum703 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum704 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum704 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum704 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum705 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum705 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum705 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89122, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148524) =
      [(89120, 2), (89121, 2), (89122, 2)])

/-- Fully split scalar CSR row 148525, above 1149469. -/
theorem row_148525 : ordinaryPi (FullData.A.row (148525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149469) := ⟨Elkies28.K28Z041.datum710.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148525 : Fin 149155) 1149469
    Elkies28.K28Z041.datum710.translatedRoot Elkies28.K28Z041.datum711.translatedRoot Elkies28.K28Z041.datum712.translatedRoot
    Elkies28.K28Z041.datum710.exponent Elkies28.K28Z041.datum711.exponent Elkies28.K28Z041.datum712.exponent
    Elkies28.K28Z041.datum710.root Elkies28.K28Z041.datum711.root Elkies28.K28Z041.datum712.root
    89127 89128 89129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum710 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum710 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum710 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum711 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum711 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum711 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum712 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum712 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum712 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148525) =
      [(89127, 2), (89128, 2), (89129, 2)])

/-- Fully split scalar CSR row 148526, above 1149509. -/
theorem row_148526 : ordinaryPi (FullData.A.row (148526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149509) := ⟨Elkies28.K28Z041.datum716.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148526 : Fin 149155) 1149509
    Elkies28.K28Z041.datum716.translatedRoot Elkies28.K28Z041.datum717.translatedRoot Elkies28.K28Z041.datum718.translatedRoot
    Elkies28.K28Z041.datum716.exponent Elkies28.K28Z041.datum717.exponent Elkies28.K28Z041.datum718.exponent
    Elkies28.K28Z041.datum716.root Elkies28.K28Z041.datum717.root Elkies28.K28Z041.datum718.root
    89133 89134 89135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum716 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum716 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum716 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum717 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum717 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum717 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum718 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum718 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum718 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148526) =
      [(89133, 2), (89134, 2), (89135, 2)])

/-- Fully split scalar CSR row 148527, above 1149539. -/
theorem row_148527 : ordinaryPi (FullData.A.row (148527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149539) := ⟨Elkies28.K28Z041.datum721.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148527 : Fin 149155) 1149539
    Elkies28.K28Z041.datum721.translatedRoot Elkies28.K28Z041.datum722.translatedRoot Elkies28.K28Z041.datum723.translatedRoot
    Elkies28.K28Z041.datum721.exponent Elkies28.K28Z041.datum722.exponent Elkies28.K28Z041.datum723.exponent
    Elkies28.K28Z041.datum721.root Elkies28.K28Z041.datum722.root Elkies28.K28Z041.datum723.root
    89138 89139 89140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum721 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum721 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum721 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum722 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum722 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum722 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum723 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum723 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum723 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148527) =
      [(89138, 2), (89139, 2), (89140, 2)])

/-- Fully split scalar CSR row 148528, above 1149569. -/
theorem row_148528 : ordinaryPi (FullData.A.row (148528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149569) := ⟨Elkies28.K28Z041.datum724.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148528 : Fin 149155) 1149569
    Elkies28.K28Z041.datum724.translatedRoot Elkies28.K28Z041.datum725.translatedRoot Elkies28.K28Z041.datum726.translatedRoot
    Elkies28.K28Z041.datum724.exponent Elkies28.K28Z041.datum725.exponent Elkies28.K28Z041.datum726.exponent
    Elkies28.K28Z041.datum724.root Elkies28.K28Z041.datum725.root Elkies28.K28Z041.datum726.root
    89141 89142 89143
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum724 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum724 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum724 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum725 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum725 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum725 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum726 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum726 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum726 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89143, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148528) =
      [(89141, 2), (89142, 2), (89143, 2)])

/-- Fully split scalar CSR row 148529, above 1149679. -/
theorem row_148529 : ordinaryPi (FullData.A.row (148529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149679) := ⟨Elkies28.K28Z041.datum731.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148529 : Fin 149155) 1149679
    Elkies28.K28Z041.datum731.translatedRoot Elkies28.K28Z041.datum732.translatedRoot Elkies28.K28Z041.datum733.translatedRoot
    Elkies28.K28Z041.datum731.exponent Elkies28.K28Z041.datum732.exponent Elkies28.K28Z041.datum733.exponent
    Elkies28.K28Z041.datum731.root Elkies28.K28Z041.datum732.root Elkies28.K28Z041.datum733.root
    89148 89149 89150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum731 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum731 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum731 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum732 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum732 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum732 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum733 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum733 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum733 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148529) =
      [(89148, 2), (89149, 2), (89150, 2)])

/-- Fully split scalar CSR row 148530, above 1149773. -/
theorem row_148530 : ordinaryPi (FullData.A.row (148530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149773) := ⟨Elkies28.K28Z041.datum735.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148530 : Fin 149155) 1149773
    Elkies28.K28Z041.datum735.translatedRoot Elkies28.K28Z041.datum736.translatedRoot Elkies28.K28Z041.datum737.translatedRoot
    Elkies28.K28Z041.datum735.exponent Elkies28.K28Z041.datum736.exponent Elkies28.K28Z041.datum737.exponent
    Elkies28.K28Z041.datum735.root Elkies28.K28Z041.datum736.root Elkies28.K28Z041.datum737.root
    89152 89153 89154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum735 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum735 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum735 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum736 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum736 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum736 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum737 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum737 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum737 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148530) =
      [(89152, 2), (89153, 2), (89154, 2)])

/-- Fully split scalar CSR row 148531, above 1149887. -/
theorem row_148531 : ordinaryPi (FullData.A.row (148531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149887) := ⟨Elkies28.K28Z041.datum741.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148531 : Fin 149155) 1149887
    Elkies28.K28Z041.datum741.translatedRoot Elkies28.K28Z041.datum742.translatedRoot Elkies28.K28Z041.datum743.translatedRoot
    Elkies28.K28Z041.datum741.exponent Elkies28.K28Z041.datum742.exponent Elkies28.K28Z041.datum743.exponent
    Elkies28.K28Z041.datum741.root Elkies28.K28Z041.datum742.root Elkies28.K28Z041.datum743.root
    89158 89159 89160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum741 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum741 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum741 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum742 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum742 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum742 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum743 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum743 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum743 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148531) =
      [(89158, 2), (89159, 2), (89160, 2)])

/-- Fully split scalar CSR row 148532, above 1149971. -/
theorem row_148532 : ordinaryPi (FullData.A.row (148532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149971) := ⟨Elkies28.K28Z041.datum749.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148532 : Fin 149155) 1149971
    Elkies28.K28Z041.datum749.translatedRoot Elkies28.K28Z041.datum750.translatedRoot Elkies28.K28Z041.datum751.translatedRoot
    Elkies28.K28Z041.datum749.exponent Elkies28.K28Z041.datum750.exponent Elkies28.K28Z041.datum751.exponent
    Elkies28.K28Z041.datum749.root Elkies28.K28Z041.datum750.root Elkies28.K28Z041.datum751.root
    89166 89167 89168
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum749 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum749 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum749 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum750 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum750 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum750 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum751 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum751 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum751 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89168, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148532) =
      [(89166, 2), (89167, 2), (89168, 2)])

/-- Fully split scalar CSR row 148533, above 1149989. -/
theorem row_148533 : ordinaryPi (FullData.A.row (148533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1149989) := ⟨Elkies28.K28Z041.datum752.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148533 : Fin 149155) 1149989
    Elkies28.K28Z041.datum752.translatedRoot Elkies28.K28Z041.datum753.translatedRoot Elkies28.K28Z041.datum754.translatedRoot
    Elkies28.K28Z041.datum752.exponent Elkies28.K28Z041.datum753.exponent Elkies28.K28Z041.datum754.exponent
    Elkies28.K28Z041.datum752.root Elkies28.K28Z041.datum753.root Elkies28.K28Z041.datum754.root
    89169 89170 89171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum752 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum752 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum752 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum753 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum753 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum753 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum754 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum754 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum754 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148533) =
      [(89169, 2), (89170, 2), (89171, 2)])

/-- Fully split scalar CSR row 148534, above 1150031. -/
theorem row_148534 : ordinaryPi (FullData.A.row (148534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150031) := ⟨Elkies28.K28Z041.datum756.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148534 : Fin 149155) 1150031
    Elkies28.K28Z041.datum756.translatedRoot Elkies28.K28Z041.datum757.translatedRoot Elkies28.K28Z041.datum758.translatedRoot
    Elkies28.K28Z041.datum756.exponent Elkies28.K28Z041.datum757.exponent Elkies28.K28Z041.datum758.exponent
    Elkies28.K28Z041.datum756.root Elkies28.K28Z041.datum757.root Elkies28.K28Z041.datum758.root
    89173 89174 89175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum756 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum756 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum756 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum757 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum757 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum757 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum758 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum758 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum758 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148534) =
      [(89173, 2), (89174, 2), (89175, 2)])

/-- Fully split scalar CSR row 148535, above 1150117. -/
theorem row_148535 : ordinaryPi (FullData.A.row (148535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150117) := ⟨Elkies28.K28Z041.datum762.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148535 : Fin 149155) 1150117
    Elkies28.K28Z041.datum762.translatedRoot Elkies28.K28Z041.datum763.translatedRoot Elkies28.K28Z041.datum764.translatedRoot
    Elkies28.K28Z041.datum762.exponent Elkies28.K28Z041.datum763.exponent Elkies28.K28Z041.datum764.exponent
    Elkies28.K28Z041.datum762.root Elkies28.K28Z041.datum763.root Elkies28.K28Z041.datum764.root
    89179 89180 89181
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum762 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum762 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum762 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum763 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum763 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum763 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum764 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum764 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum764 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89181, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148535) =
      [(89179, 2), (89180, 2), (89181, 2)])

/-- Fully split scalar CSR row 148536, above 1150151. -/
theorem row_148536 : ordinaryPi (FullData.A.row (148536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150151) := ⟨Elkies28.K28Z041.datum766.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148536 : Fin 149155) 1150151
    Elkies28.K28Z041.datum766.translatedRoot Elkies28.K28Z041.datum767.translatedRoot Elkies28.K28Z041.datum768.translatedRoot
    Elkies28.K28Z041.datum766.exponent Elkies28.K28Z041.datum767.exponent Elkies28.K28Z041.datum768.exponent
    Elkies28.K28Z041.datum766.root Elkies28.K28Z041.datum767.root Elkies28.K28Z041.datum768.root
    89183 89184 89185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum766 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum766 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum766 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum767 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum767 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum767 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum768 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum768 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum768 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148536) =
      [(89183, 2), (89184, 2), (89185, 2)])

/-- Fully split scalar CSR row 148537, above 1150229. -/
theorem row_148537 : ordinaryPi (FullData.A.row (148537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150229) := ⟨Elkies28.K28Z041.datum772.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148537 : Fin 149155) 1150229
    Elkies28.K28Z041.datum772.translatedRoot Elkies28.K28Z041.datum773.translatedRoot Elkies28.K28Z041.datum774.translatedRoot
    Elkies28.K28Z041.datum772.exponent Elkies28.K28Z041.datum773.exponent Elkies28.K28Z041.datum774.exponent
    Elkies28.K28Z041.datum772.root Elkies28.K28Z041.datum773.root Elkies28.K28Z041.datum774.root
    89189 89190 89191
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum772 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum772 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum772 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum773 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum773 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum773 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum774 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum774 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum774 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89191, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148537) =
      [(89189, 2), (89190, 2), (89191, 2)])

/-- Fully split scalar CSR row 148538, above 1150249. -/
theorem row_148538 : ordinaryPi (FullData.A.row (148538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150249) := ⟨Elkies28.K28Z041.datum775.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148538 : Fin 149155) 1150249
    Elkies28.K28Z041.datum775.translatedRoot Elkies28.K28Z041.datum776.translatedRoot Elkies28.K28Z041.datum777.translatedRoot
    Elkies28.K28Z041.datum775.exponent Elkies28.K28Z041.datum776.exponent Elkies28.K28Z041.datum777.exponent
    Elkies28.K28Z041.datum775.root Elkies28.K28Z041.datum776.root Elkies28.K28Z041.datum777.root
    89192 89193 89194
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum775 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum775 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum775 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum776 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum776 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum776 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum777 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum777 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum777 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89194, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148538) =
      [(89192, 2), (89193, 2), (89194, 2)])

/-- Fully split scalar CSR row 148539, above 1150351. -/
theorem row_148539 : ordinaryPi (FullData.A.row (148539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150351) := ⟨Elkies28.K28Z041.datum779.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148539 : Fin 149155) 1150351
    Elkies28.K28Z041.datum779.translatedRoot Elkies28.K28Z041.datum780.translatedRoot Elkies28.K28Z041.datum781.translatedRoot
    Elkies28.K28Z041.datum779.exponent Elkies28.K28Z041.datum780.exponent Elkies28.K28Z041.datum781.exponent
    Elkies28.K28Z041.datum779.root Elkies28.K28Z041.datum780.root Elkies28.K28Z041.datum781.root
    89196 89197 89198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum779 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum779 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum779 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum780 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum780 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum780 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum781 ∈ Elkies28.K28C445.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum781 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum781 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148539) =
      [(89196, 2), (89197, 2), (89198, 2)])

/-- Fully split scalar CSR row 148540, above 1150411. -/
theorem row_148540 : ordinaryPi (FullData.A.row (148540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150411) := ⟨Elkies28.K28Z041.datum784.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148540 : Fin 149155) 1150411
    Elkies28.K28Z041.datum784.translatedRoot Elkies28.K28Z041.datum785.translatedRoot Elkies28.K28Z041.datum786.translatedRoot
    Elkies28.K28Z041.datum784.exponent Elkies28.K28Z041.datum785.exponent Elkies28.K28Z041.datum786.exponent
    Elkies28.K28Z041.datum784.root Elkies28.K28Z041.datum785.root Elkies28.K28Z041.datum786.root
    89201 89202 89203
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum784 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum784 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum784 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum785 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum785 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum785 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum786 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum786 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum786 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89203, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148540) =
      [(89201, 2), (89202, 2), (89203, 2)])

/-- Fully split scalar CSR row 148541, above 1150421. -/
theorem row_148541 : ordinaryPi (FullData.A.row (148541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150421) := ⟨Elkies28.K28Z041.datum788.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148541 : Fin 149155) 1150421
    Elkies28.K28Z041.datum788.translatedRoot Elkies28.K28Z041.datum789.translatedRoot Elkies28.K28Z041.datum790.translatedRoot
    Elkies28.K28Z041.datum788.exponent Elkies28.K28Z041.datum789.exponent Elkies28.K28Z041.datum790.exponent
    Elkies28.K28Z041.datum788.root Elkies28.K28Z041.datum789.root Elkies28.K28Z041.datum790.root
    89205 89206 89207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum788 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum788 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum788 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum789 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum789 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum789 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum790 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum790 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum790 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148541) =
      [(89205, 2), (89206, 2), (89207, 2)])

/-- Fully split scalar CSR row 148542, above 1150447. -/
theorem row_148542 : ordinaryPi (FullData.A.row (148542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150447) := ⟨Elkies28.K28Z041.datum792.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148542 : Fin 149155) 1150447
    Elkies28.K28Z041.datum792.translatedRoot Elkies28.K28Z041.datum793.translatedRoot Elkies28.K28Z041.datum794.translatedRoot
    Elkies28.K28Z041.datum792.exponent Elkies28.K28Z041.datum793.exponent Elkies28.K28Z041.datum794.exponent
    Elkies28.K28Z041.datum792.root Elkies28.K28Z041.datum793.root Elkies28.K28Z041.datum794.root
    89209 89210 89211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum792 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum792 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum792 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum793 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum793 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum793 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum794 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum794 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum794 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148542) =
      [(89209, 2), (89210, 2), (89211, 2)])

/-- Fully split scalar CSR row 148543, above 1150631. -/
theorem row_148543 : ordinaryPi (FullData.A.row (148543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150631) := ⟨Elkies28.K28Z041.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148543 : Fin 149155) 1150631
    Elkies28.K28Z041.datum803.translatedRoot Elkies28.K28Z041.datum804.translatedRoot Elkies28.K28Z041.datum805.translatedRoot
    Elkies28.K28Z041.datum803.exponent Elkies28.K28Z041.datum804.exponent Elkies28.K28Z041.datum805.exponent
    Elkies28.K28Z041.datum803.root Elkies28.K28Z041.datum804.root Elkies28.K28Z041.datum805.root
    89220 89221 89222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum803 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum803 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum803 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum804 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum804 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum804 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum805 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum805 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum805 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148543) =
      [(89220, 2), (89221, 2), (89222, 2)])

/-- Fully split scalar CSR row 148544, above 1150729. -/
theorem row_148544 : ordinaryPi (FullData.A.row (148544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150729) := ⟨Elkies28.K28Z041.datum809.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148544 : Fin 149155) 1150729
    Elkies28.K28Z041.datum809.translatedRoot Elkies28.K28Z041.datum810.translatedRoot Elkies28.K28Z041.datum811.translatedRoot
    Elkies28.K28Z041.datum809.exponent Elkies28.K28Z041.datum810.exponent Elkies28.K28Z041.datum811.exponent
    Elkies28.K28Z041.datum809.root Elkies28.K28Z041.datum810.root Elkies28.K28Z041.datum811.root
    89226 89227 89228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum809 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum809 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum809 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum810 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum810 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum810 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum811 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum811 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum811 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148544) =
      [(89226, 2), (89227, 2), (89228, 2)])

/-- Fully split scalar CSR row 148545, above 1150741. -/
theorem row_148545 : ordinaryPi (FullData.A.row (148545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1150741) := ⟨Elkies28.K28Z041.datum813.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148545 : Fin 149155) 1150741
    Elkies28.K28Z041.datum813.translatedRoot Elkies28.K28Z041.datum814.translatedRoot Elkies28.K28Z041.datum815.translatedRoot
    Elkies28.K28Z041.datum813.exponent Elkies28.K28Z041.datum814.exponent Elkies28.K28Z041.datum815.exponent
    Elkies28.K28Z041.datum813.root Elkies28.K28Z041.datum814.root Elkies28.K28Z041.datum815.root
    89230 89231 89232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum813 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum813 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum813 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum814 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum814 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum814 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum815 ∈ Elkies28.K28C446.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum815 ∈ Elkies28.K28T00N055.rawData := by
        rw [Elkies28.K28T00N055.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum815 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148545) =
      [(89230, 2), (89231, 2), (89232, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
