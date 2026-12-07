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
/-- Fully split scalar CSR row 141146, above 543841. -/
theorem row_141146 : ordinaryPi (FullData.A.row (141146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543841) := ⟨Elkies28.K28Q068.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141146 : Fin 149155) 543841
    Elkies28.K28Q068.datum192.translatedRoot Elkies28.K28Q068.datum193.translatedRoot Elkies28.K28Q068.datum194.translatedRoot
    Elkies28.K28Q068.datum192.exponent Elkies28.K28Q068.datum193.exponent Elkies28.K28Q068.datum194.exponent
    Elkies28.K28Q068.datum192.root Elkies28.K28Q068.datum193.root Elkies28.K28Q068.datum194.root
    44809 44810 44811
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum192 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum192 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum192 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum193 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum193 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum193 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum194 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum194 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44811, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141146) =
      [(44809, 2), (44810, 2), (44811, 2)])

/-- Fully split scalar CSR row 141147, above 543967. -/
theorem row_141147 : ordinaryPi (FullData.A.row (141147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 543967) := ⟨Elkies28.K28Q068.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141147 : Fin 149155) 543967
    Elkies28.K28Q068.datum202.translatedRoot Elkies28.K28Q068.datum203.translatedRoot Elkies28.K28Q068.datum204.translatedRoot
    Elkies28.K28Q068.datum202.exponent Elkies28.K28Q068.datum203.exponent Elkies28.K28Q068.datum204.exponent
    Elkies28.K28Q068.datum202.root Elkies28.K28Q068.datum203.root Elkies28.K28Q068.datum204.root
    44819 44820 44821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum202 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum202 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum203 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum203 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum204 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum204 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141147) =
      [(44819, 2), (44820, 2), (44821, 2)])

/-- Fully split scalar CSR row 141148, above 544001. -/
theorem row_141148 : ordinaryPi (FullData.A.row (141148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544001) := ⟨Elkies28.K28Q068.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141148 : Fin 149155) 544001
    Elkies28.K28Q068.datum207.translatedRoot Elkies28.K28Q068.datum208.translatedRoot Elkies28.K28Q068.datum209.translatedRoot
    Elkies28.K28Q068.datum207.exponent Elkies28.K28Q068.datum208.exponent Elkies28.K28Q068.datum209.exponent
    Elkies28.K28Q068.datum207.root Elkies28.K28Q068.datum208.root Elkies28.K28Q068.datum209.root
    44824 44825 44826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum207 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum207 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum208 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum208 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum209 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum209 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141148) =
      [(44824, 2), (44825, 2), (44826, 2)])

/-- Fully split scalar CSR row 141149, above 544007. -/
theorem row_141149 : ordinaryPi (FullData.A.row (141149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544007) := ⟨Elkies28.K28Q068.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141149 : Fin 149155) 544007
    Elkies28.K28Q068.datum210.translatedRoot Elkies28.K28Q068.datum211.translatedRoot Elkies28.K28Q068.datum212.translatedRoot
    Elkies28.K28Q068.datum210.exponent Elkies28.K28Q068.datum211.exponent Elkies28.K28Q068.datum212.exponent
    Elkies28.K28Q068.datum210.root Elkies28.K28Q068.datum211.root Elkies28.K28Q068.datum212.root
    44827 44828 44829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum210 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum210 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum211 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum211 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum212 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum212 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum212 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141149) =
      [(44827, 2), (44828, 2), (44829, 2)])

/-- Fully split scalar CSR row 141150, above 544031. -/
theorem row_141150 : ordinaryPi (FullData.A.row (141150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544031) := ⟨Elkies28.K28Q068.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141150 : Fin 149155) 544031
    Elkies28.K28Q068.datum215.translatedRoot Elkies28.K28Q068.datum216.translatedRoot Elkies28.K28Q068.datum217.translatedRoot
    Elkies28.K28Q068.datum215.exponent Elkies28.K28Q068.datum216.exponent Elkies28.K28Q068.datum217.exponent
    Elkies28.K28Q068.datum215.root Elkies28.K28Q068.datum216.root Elkies28.K28Q068.datum217.root
    44832 44833 44834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum215 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum215 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum216 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum216 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum217 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum217 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141150) =
      [(44832, 2), (44833, 2), (44834, 2)])

/-- Fully split scalar CSR row 141151, above 544177. -/
theorem row_141151 : ordinaryPi (FullData.A.row (141151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544177) := ⟨Elkies28.K28Q068.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141151 : Fin 149155) 544177
    Elkies28.K28Q068.datum223.translatedRoot Elkies28.K28Q068.datum224.translatedRoot Elkies28.K28Q068.datum225.translatedRoot
    Elkies28.K28Q068.datum223.exponent Elkies28.K28Q068.datum224.exponent Elkies28.K28Q068.datum225.exponent
    Elkies28.K28Q068.datum223.root Elkies28.K28Q068.datum224.root Elkies28.K28Q068.datum225.root
    44840 44841 44842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum223 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum223 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum223 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum224 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum224 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum225 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum225 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141151) =
      [(44840, 2), (44841, 2), (44842, 2)])

/-- Fully split scalar CSR row 141152, above 544259. -/
theorem row_141152 : ordinaryPi (FullData.A.row (141152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544259) := ⟨Elkies28.K28Q068.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141152 : Fin 149155) 544259
    Elkies28.K28Q068.datum228.translatedRoot Elkies28.K28Q068.datum229.translatedRoot Elkies28.K28Q068.datum230.translatedRoot
    Elkies28.K28Q068.datum228.exponent Elkies28.K28Q068.datum229.exponent Elkies28.K28Q068.datum230.exponent
    Elkies28.K28Q068.datum228.root Elkies28.K28Q068.datum229.root Elkies28.K28Q068.datum230.root
    44845 44846 44847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum228 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum228 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum229 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum229 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum229 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum230 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum230 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum230 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141152) =
      [(44845, 2), (44846, 2), (44847, 2)])

/-- Fully split scalar CSR row 141153, above 544279. -/
theorem row_141153 : ordinaryPi (FullData.A.row (141153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544279) := ⟨Elkies28.K28Q068.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141153 : Fin 149155) 544279
    Elkies28.K28Q068.datum232.translatedRoot Elkies28.K28Q068.datum233.translatedRoot Elkies28.K28Q068.datum234.translatedRoot
    Elkies28.K28Q068.datum232.exponent Elkies28.K28Q068.datum233.exponent Elkies28.K28Q068.datum234.exponent
    Elkies28.K28Q068.datum232.root Elkies28.K28Q068.datum233.root Elkies28.K28Q068.datum234.root
    44849 44850 44851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum232 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum232 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum232 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum233 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum233 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum233 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum234 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum234 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum234 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141153) =
      [(44849, 2), (44850, 2), (44851, 2)])

/-- Fully split scalar CSR row 141154, above 544471. -/
theorem row_141154 : ordinaryPi (FullData.A.row (141154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544471) := ⟨Elkies28.K28Q068.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141154 : Fin 149155) 544471
    Elkies28.K28Q068.datum236.translatedRoot Elkies28.K28Q068.datum237.translatedRoot Elkies28.K28Q068.datum238.translatedRoot
    Elkies28.K28Q068.datum236.exponent Elkies28.K28Q068.datum237.exponent Elkies28.K28Q068.datum238.exponent
    Elkies28.K28Q068.datum236.root Elkies28.K28Q068.datum237.root Elkies28.K28Q068.datum238.root
    44853 44854 44855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum236 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum236 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum237 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum237 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum238 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum238 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141154) =
      [(44853, 2), (44854, 2), (44855, 2)])

/-- Fully split scalar CSR row 141155, above 544477. -/
theorem row_141155 : ordinaryPi (FullData.A.row (141155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544477) := ⟨Elkies28.K28Q068.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141155 : Fin 149155) 544477
    Elkies28.K28Q068.datum239.translatedRoot Elkies28.K28Q068.datum240.translatedRoot Elkies28.K28Q068.datum241.translatedRoot
    Elkies28.K28Q068.datum239.exponent Elkies28.K28Q068.datum240.exponent Elkies28.K28Q068.datum241.exponent
    Elkies28.K28Q068.datum239.root Elkies28.K28Q068.datum240.root Elkies28.K28Q068.datum241.root
    44856 44857 44858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum239 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum239 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum240 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum240 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum240 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum241 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum241 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum241 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141155) =
      [(44856, 2), (44857, 2), (44858, 2)])

/-- Fully split scalar CSR row 141156, above 544487. -/
theorem row_141156 : ordinaryPi (FullData.A.row (141156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544487) := ⟨Elkies28.K28Q068.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141156 : Fin 149155) 544487
    Elkies28.K28Q068.datum242.translatedRoot Elkies28.K28Q068.datum243.translatedRoot Elkies28.K28Q068.datum244.translatedRoot
    Elkies28.K28Q068.datum242.exponent Elkies28.K28Q068.datum243.exponent Elkies28.K28Q068.datum244.exponent
    Elkies28.K28Q068.datum242.root Elkies28.K28Q068.datum243.root Elkies28.K28Q068.datum244.root
    44859 44860 44861
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum242 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum242 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum242 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum243 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum243 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum244 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum244 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum244 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44861, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141156) =
      [(44859, 2), (44860, 2), (44861, 2)])

/-- Fully split scalar CSR row 141157, above 544513. -/
theorem row_141157 : ordinaryPi (FullData.A.row (141157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544513) := ⟨Elkies28.K28Q068.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141157 : Fin 149155) 544513
    Elkies28.K28Q068.datum245.translatedRoot Elkies28.K28Q068.datum246.translatedRoot Elkies28.K28Q068.datum247.translatedRoot
    Elkies28.K28Q068.datum245.exponent Elkies28.K28Q068.datum246.exponent Elkies28.K28Q068.datum247.exponent
    Elkies28.K28Q068.datum245.root Elkies28.K28Q068.datum246.root Elkies28.K28Q068.datum247.root
    44862 44863 44864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum245 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum245 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum245 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum246 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum246 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum247 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum247 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141157) =
      [(44862, 2), (44863, 2), (44864, 2)])

/-- Fully split scalar CSR row 141158, above 544667. -/
theorem row_141158 : ordinaryPi (FullData.A.row (141158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544667) := ⟨Elkies28.K28Q068.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141158 : Fin 149155) 544667
    Elkies28.K28Q068.datum254.translatedRoot Elkies28.K28Q068.datum255.translatedRoot Elkies28.K28Q068.datum256.translatedRoot
    Elkies28.K28Q068.datum254.exponent Elkies28.K28Q068.datum255.exponent Elkies28.K28Q068.datum256.exponent
    Elkies28.K28Q068.datum254.root Elkies28.K28Q068.datum255.root Elkies28.K28Q068.datum256.root
    44871 44872 44873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum254 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum254 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum255 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum255 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum256 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum256 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141158) =
      [(44871, 2), (44872, 2), (44873, 2)])

/-- Fully split scalar CSR row 141159, above 544727. -/
theorem row_141159 : ordinaryPi (FullData.A.row (141159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544727) := ⟨Elkies28.K28Q068.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141159 : Fin 149155) 544727
    Elkies28.K28Q068.datum261.translatedRoot Elkies28.K28Q068.datum262.translatedRoot Elkies28.K28Q068.datum263.translatedRoot
    Elkies28.K28Q068.datum261.exponent Elkies28.K28Q068.datum262.exponent Elkies28.K28Q068.datum263.exponent
    Elkies28.K28Q068.datum261.root Elkies28.K28Q068.datum262.root Elkies28.K28Q068.datum263.root
    44878 44879 44880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum261 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum261 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum261 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum262 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum262 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum262 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum263 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum263 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum263 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141159) =
      [(44878, 2), (44879, 2), (44880, 2)])

/-- Fully split scalar CSR row 141160, above 544837. -/
theorem row_141160 : ordinaryPi (FullData.A.row (141160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544837) := ⟨Elkies28.K28Q068.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141160 : Fin 149155) 544837
    Elkies28.K28Q068.datum267.translatedRoot Elkies28.K28Q068.datum268.translatedRoot Elkies28.K28Q068.datum269.translatedRoot
    Elkies28.K28Q068.datum267.exponent Elkies28.K28Q068.datum268.exponent Elkies28.K28Q068.datum269.exponent
    Elkies28.K28Q068.datum267.root Elkies28.K28Q068.datum268.root Elkies28.K28Q068.datum269.root
    44884 44885 44886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum267 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum267 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum267 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum268 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum268 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum269 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum269 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum269 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141160) =
      [(44884, 2), (44885, 2), (44886, 2)])

/-- Fully split scalar CSR row 141161, above 544937. -/
theorem row_141161 : ordinaryPi (FullData.A.row (141161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 544937) := ⟨Elkies28.K28Q068.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141161 : Fin 149155) 544937
    Elkies28.K28Q068.datum278.translatedRoot Elkies28.K28Q068.datum279.translatedRoot Elkies28.K28Q068.datum280.translatedRoot
    Elkies28.K28Q068.datum278.exponent Elkies28.K28Q068.datum279.exponent Elkies28.K28Q068.datum280.exponent
    Elkies28.K28Q068.datum278.root Elkies28.K28Q068.datum279.root Elkies28.K28Q068.datum280.root
    44895 44896 44897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum278 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum278 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum278 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum279 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum279 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum279 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum280 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum280 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum280 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141161) =
      [(44895, 2), (44896, 2), (44897, 2)])

/-- Fully split scalar CSR row 141162, above 545093. -/
theorem row_141162 : ordinaryPi (FullData.A.row (141162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 545093) := ⟨Elkies28.K28Q068.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141162 : Fin 149155) 545093
    Elkies28.K28Q068.datum286.translatedRoot Elkies28.K28Q068.datum287.translatedRoot Elkies28.K28Q068.datum288.translatedRoot
    Elkies28.K28Q068.datum286.exponent Elkies28.K28Q068.datum287.exponent Elkies28.K28Q068.datum288.exponent
    Elkies28.K28Q068.datum286.root Elkies28.K28Q068.datum287.root Elkies28.K28Q068.datum288.root
    44903 44904 44905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum286 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum286 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum287 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum287 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum288 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum288 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141162) =
      [(44903, 2), (44904, 2), (44905, 2)])

/-- Fully split scalar CSR row 141163, above 545131. -/
theorem row_141163 : ordinaryPi (FullData.A.row (141163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 545131) := ⟨Elkies28.K28Q068.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141163 : Fin 149155) 545131
    Elkies28.K28Q068.datum289.translatedRoot Elkies28.K28Q068.datum290.translatedRoot Elkies28.K28Q068.datum291.translatedRoot
    Elkies28.K28Q068.datum289.exponent Elkies28.K28Q068.datum290.exponent Elkies28.K28Q068.datum291.exponent
    Elkies28.K28Q068.datum289.root Elkies28.K28Q068.datum290.root Elkies28.K28Q068.datum291.root
    44906 44907 44908
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum289 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum289 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum289 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum290 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum290 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum290 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum291 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum291 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44908, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141163) =
      [(44906, 2), (44907, 2), (44908, 2)])

/-- Fully split scalar CSR row 141164, above 545161. -/
theorem row_141164 : ordinaryPi (FullData.A.row (141164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 545161) := ⟨Elkies28.K28Q068.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141164 : Fin 149155) 545161
    Elkies28.K28Q068.datum294.translatedRoot Elkies28.K28Q068.datum295.translatedRoot Elkies28.K28Q068.datum296.translatedRoot
    Elkies28.K28Q068.datum294.exponent Elkies28.K28Q068.datum295.exponent Elkies28.K28Q068.datum296.exponent
    Elkies28.K28Q068.datum294.root Elkies28.K28Q068.datum295.root Elkies28.K28Q068.datum296.root
    44911 44912 44913
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum294 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum294 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum294 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum295 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum295 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum295 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum296 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum296 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum296 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44913, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141164) =
      [(44911, 2), (44912, 2), (44913, 2)])

/-- Fully split scalar CSR row 141165, above 545449. -/
theorem row_141165 : ordinaryPi (FullData.A.row (141165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 545449) := ⟨Elkies28.K28Q068.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141165 : Fin 149155) 545449
    Elkies28.K28Q068.datum304.translatedRoot Elkies28.K28Q068.datum305.translatedRoot Elkies28.K28Q068.datum306.translatedRoot
    Elkies28.K28Q068.datum304.exponent Elkies28.K28Q068.datum305.exponent Elkies28.K28Q068.datum306.exponent
    Elkies28.K28Q068.datum304.root Elkies28.K28Q068.datum305.root Elkies28.K28Q068.datum306.root
    44921 44922 44923
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum304 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum304 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum305 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum305 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum306 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum306 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44923, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141165) =
      [(44921, 2), (44922, 2), (44923, 2)])

/-- Fully split scalar CSR row 141166, above 545527. -/
theorem row_141166 : ordinaryPi (FullData.A.row (141166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 545527) := ⟨Elkies28.K28Q068.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141166 : Fin 149155) 545527
    Elkies28.K28Q068.datum310.translatedRoot Elkies28.K28Q068.datum311.translatedRoot Elkies28.K28Q068.datum312.translatedRoot
    Elkies28.K28Q068.datum310.exponent Elkies28.K28Q068.datum311.exponent Elkies28.K28Q068.datum312.exponent
    Elkies28.K28Q068.datum310.root Elkies28.K28Q068.datum311.root Elkies28.K28Q068.datum312.root
    44927 44928 44929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum310 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum310 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum310 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum311 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum311 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum312 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum312 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141166) =
      [(44927, 2), (44928, 2), (44929, 2)])

/-- Fully split scalar CSR row 141167, above 545549. -/
theorem row_141167 : ordinaryPi (FullData.A.row (141167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 545549) := ⟨Elkies28.K28Q068.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141167 : Fin 149155) 545549
    Elkies28.K28Q068.datum314.translatedRoot Elkies28.K28Q068.datum315.translatedRoot Elkies28.K28Q068.datum316.translatedRoot
    Elkies28.K28Q068.datum314.exponent Elkies28.K28Q068.datum315.exponent Elkies28.K28Q068.datum316.exponent
    Elkies28.K28Q068.datum314.root Elkies28.K28Q068.datum315.root Elkies28.K28Q068.datum316.root
    44931 44932 44933
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum314 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum314 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum314 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum315 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum315 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum315 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum316 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum316 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum316 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44933, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141167) =
      [(44931, 2), (44932, 2), (44933, 2)])

/-- Fully split scalar CSR row 141168, above 545651. -/
theorem row_141168 : ordinaryPi (FullData.A.row (141168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 545651) := ⟨Elkies28.K28Q068.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141168 : Fin 149155) 545651
    Elkies28.K28Q068.datum322.translatedRoot Elkies28.K28Q068.datum323.translatedRoot Elkies28.K28Q068.datum324.translatedRoot
    Elkies28.K28Q068.datum322.exponent Elkies28.K28Q068.datum323.exponent Elkies28.K28Q068.datum324.exponent
    Elkies28.K28Q068.datum322.root Elkies28.K28Q068.datum323.root Elkies28.K28Q068.datum324.root
    44939 44940 44941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum322 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum322 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum322 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum323 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum323 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum323 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum324 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum324 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum324 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141168) =
      [(44939, 2), (44940, 2), (44941, 2)])

/-- Fully split scalar CSR row 141169, above 545893. -/
theorem row_141169 : ordinaryPi (FullData.A.row (141169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 545893) := ⟨Elkies28.K28Q068.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141169 : Fin 149155) 545893
    Elkies28.K28Q068.datum331.translatedRoot Elkies28.K28Q068.datum332.translatedRoot Elkies28.K28Q068.datum333.translatedRoot
    Elkies28.K28Q068.datum331.exponent Elkies28.K28Q068.datum332.exponent Elkies28.K28Q068.datum333.exponent
    Elkies28.K28Q068.datum331.root Elkies28.K28Q068.datum332.root Elkies28.K28Q068.datum333.root
    44948 44949 44950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum331 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum331 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum332 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum332 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum333 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum333 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum333 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141169) =
      [(44948, 2), (44949, 2), (44950, 2)])

/-- Fully split scalar CSR row 141170, above 546017. -/
theorem row_141170 : ordinaryPi (FullData.A.row (141170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 546017) := ⟨Elkies28.K28Q068.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141170 : Fin 149155) 546017
    Elkies28.K28Q068.datum341.translatedRoot Elkies28.K28Q068.datum342.translatedRoot Elkies28.K28Q068.datum343.translatedRoot
    Elkies28.K28Q068.datum341.exponent Elkies28.K28Q068.datum342.exponent Elkies28.K28Q068.datum343.exponent
    Elkies28.K28Q068.datum341.root Elkies28.K28Q068.datum342.root Elkies28.K28Q068.datum343.root
    44958 44959 44960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum341 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum341 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum342 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum342 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum342 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum343 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum343 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum343 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141170) =
      [(44958, 2), (44959, 2), (44960, 2)])

/-- Fully split scalar CSR row 141171, above 546071. -/
theorem row_141171 : ordinaryPi (FullData.A.row (141171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 546071) := ⟨Elkies28.K28Q068.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141171 : Fin 149155) 546071
    Elkies28.K28Q068.datum346.translatedRoot Elkies28.K28Q068.datum347.translatedRoot Elkies28.K28Q068.datum348.translatedRoot
    Elkies28.K28Q068.datum346.exponent Elkies28.K28Q068.datum347.exponent Elkies28.K28Q068.datum348.exponent
    Elkies28.K28Q068.datum346.root Elkies28.K28Q068.datum347.root Elkies28.K28Q068.datum348.root
    44963 44964 44965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum346 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum346 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum346 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum347 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum347 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum347 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum348 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum348 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141171) =
      [(44963, 2), (44964, 2), (44965, 2)])

/-- Fully split scalar CSR row 141172, above 546151. -/
theorem row_141172 : ordinaryPi (FullData.A.row (141172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 546151) := ⟨Elkies28.K28Q068.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141172 : Fin 149155) 546151
    Elkies28.K28Q068.datum353.translatedRoot Elkies28.K28Q068.datum354.translatedRoot Elkies28.K28Q068.datum355.translatedRoot
    Elkies28.K28Q068.datum353.exponent Elkies28.K28Q068.datum354.exponent Elkies28.K28Q068.datum355.exponent
    Elkies28.K28Q068.datum353.root Elkies28.K28Q068.datum354.root Elkies28.K28Q068.datum355.root
    44970 44971 44972
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum353 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum353 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum354 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum354 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum355 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum355 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum355 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44972, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141172) =
      [(44970, 2), (44971, 2), (44972, 2)])

/-- Fully split scalar CSR row 141173, above 546173. -/
theorem row_141173 : ordinaryPi (FullData.A.row (141173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 546173) := ⟨Elkies28.K28Q068.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141173 : Fin 149155) 546173
    Elkies28.K28Q068.datum356.translatedRoot Elkies28.K28Q068.datum357.translatedRoot Elkies28.K28Q068.datum358.translatedRoot
    Elkies28.K28Q068.datum356.exponent Elkies28.K28Q068.datum357.exponent Elkies28.K28Q068.datum358.exponent
    Elkies28.K28Q068.datum356.root Elkies28.K28Q068.datum357.root Elkies28.K28Q068.datum358.root
    44973 44974 44975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum356 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum356 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum356 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum357 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum357 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum357 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum358 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum358 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum358 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141173) =
      [(44973, 2), (44974, 2), (44975, 2)])

/-- Fully split scalar CSR row 141174, above 546253. -/
theorem row_141174 : ordinaryPi (FullData.A.row (141174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 546253) := ⟨Elkies28.K28Q068.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141174 : Fin 149155) 546253
    Elkies28.K28Q068.datum363.translatedRoot Elkies28.K28Q068.datum364.translatedRoot Elkies28.K28Q068.datum365.translatedRoot
    Elkies28.K28Q068.datum363.exponent Elkies28.K28Q068.datum364.exponent Elkies28.K28Q068.datum365.exponent
    Elkies28.K28Q068.datum363.root Elkies28.K28Q068.datum364.root Elkies28.K28Q068.datum365.root
    44980 44981 44982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum363 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum363 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum364 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum364 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum365 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum365 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141174) =
      [(44980, 2), (44981, 2), (44982, 2)])

/-- Fully split scalar CSR row 141175, above 546317. -/
theorem row_141175 : ordinaryPi (FullData.A.row (141175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 546317) := ⟨Elkies28.K28Q068.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141175 : Fin 149155) 546317
    Elkies28.K28Q068.datum369.translatedRoot Elkies28.K28Q068.datum370.translatedRoot Elkies28.K28Q068.datum371.translatedRoot
    Elkies28.K28Q068.datum369.exponent Elkies28.K28Q068.datum370.exponent Elkies28.K28Q068.datum371.exponent
    Elkies28.K28Q068.datum369.root Elkies28.K28Q068.datum370.root Elkies28.K28Q068.datum371.root
    44986 44987 44988
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum369 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum369 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum370 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum370 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum371 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum371 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum371 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44988, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141175) =
      [(44986, 2), (44987, 2), (44988, 2)])

/-- Fully split scalar CSR row 141176, above 546373. -/
theorem row_141176 : ordinaryPi (FullData.A.row (141176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 546373) := ⟨Elkies28.K28Q068.datum377.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141176 : Fin 149155) 546373
    Elkies28.K28Q068.datum377.translatedRoot Elkies28.K28Q068.datum378.translatedRoot Elkies28.K28Q068.datum379.translatedRoot
    Elkies28.K28Q068.datum377.exponent Elkies28.K28Q068.datum378.exponent Elkies28.K28Q068.datum379.exponent
    Elkies28.K28Q068.datum377.root Elkies28.K28Q068.datum378.root Elkies28.K28Q068.datum379.root
    44994 44995 44996
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum377 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum377 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum377 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum378 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum378 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum378 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum379 ∈ Elkies28.K28C224.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum379 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum379 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44996, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141176) =
      [(44994, 2), (44995, 2), (44996, 2)])

/-- Fully split scalar CSR row 141177, above 546691. -/
theorem row_141177 : ordinaryPi (FullData.A.row (141177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 546691) := ⟨Elkies28.K28Q068.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141177 : Fin 149155) 546691
    Elkies28.K28Q068.datum390.translatedRoot Elkies28.K28Q068.datum391.translatedRoot Elkies28.K28Q068.datum392.translatedRoot
    Elkies28.K28Q068.datum390.exponent Elkies28.K28Q068.datum391.exponent Elkies28.K28Q068.datum392.exponent
    Elkies28.K28Q068.datum390.root Elkies28.K28Q068.datum391.root Elkies28.K28Q068.datum392.root
    45007 45008 45009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum390 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum390 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum391 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum391 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum392 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum392 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum392 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q068.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141177) =
      [(45007, 2), (45008, 2), (45009, 2)])

/-- Fully split scalar CSR row 141178, above 547007. -/
theorem row_141178 : ordinaryPi (FullData.A.row (141178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 547007) := ⟨Elkies28.K28Q069.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141178 : Fin 149155) 547007
    Elkies28.K28Q069.datum001.translatedRoot Elkies28.K28Q069.datum002.translatedRoot Elkies28.K28Q069.datum003.translatedRoot
    Elkies28.K28Q069.datum001.exponent Elkies28.K28Q069.datum002.exponent Elkies28.K28Q069.datum003.exponent
    Elkies28.K28Q069.datum001.root Elkies28.K28Q069.datum002.root Elkies28.K28Q069.datum003.root
    45018 45019 45020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum001 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum001 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum001 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum002 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum002 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum002 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum003 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum003 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum003 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141178) =
      [(45018, 2), (45019, 2), (45020, 2)])

/-- Fully split scalar CSR row 141179, above 547061. -/
theorem row_141179 : ordinaryPi (FullData.A.row (141179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 547061) := ⟨Elkies28.K28Q069.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141179 : Fin 149155) 547061
    Elkies28.K28Q069.datum005.translatedRoot Elkies28.K28Q069.datum006.translatedRoot Elkies28.K28Q069.datum007.translatedRoot
    Elkies28.K28Q069.datum005.exponent Elkies28.K28Q069.datum006.exponent Elkies28.K28Q069.datum007.exponent
    Elkies28.K28Q069.datum005.root Elkies28.K28Q069.datum006.root Elkies28.K28Q069.datum007.root
    45022 45023 45024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum005 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum005 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum005 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum006 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum006 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum006 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum007 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum007 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum007 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141179) =
      [(45022, 2), (45023, 2), (45024, 2)])

/-- Fully split scalar CSR row 141180, above 547291. -/
theorem row_141180 : ordinaryPi (FullData.A.row (141180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 547291) := ⟨Elkies28.K28Q069.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141180 : Fin 149155) 547291
    Elkies28.K28Q069.datum018.translatedRoot Elkies28.K28Q069.datum019.translatedRoot Elkies28.K28Q069.datum020.translatedRoot
    Elkies28.K28Q069.datum018.exponent Elkies28.K28Q069.datum019.exponent Elkies28.K28Q069.datum020.exponent
    Elkies28.K28Q069.datum018.root Elkies28.K28Q069.datum019.root Elkies28.K28Q069.datum020.root
    45035 45036 45037
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum018 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum018 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum018 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum019 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum019 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum020 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum020 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45037, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141180) =
      [(45035, 2), (45036, 2), (45037, 2)])

/-- Fully split scalar CSR row 141181, above 547301. -/
theorem row_141181 : ordinaryPi (FullData.A.row (141181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 547301) := ⟨Elkies28.K28Q069.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141181 : Fin 149155) 547301
    Elkies28.K28Q069.datum021.translatedRoot Elkies28.K28Q069.datum022.translatedRoot Elkies28.K28Q069.datum023.translatedRoot
    Elkies28.K28Q069.datum021.exponent Elkies28.K28Q069.datum022.exponent Elkies28.K28Q069.datum023.exponent
    Elkies28.K28Q069.datum021.root Elkies28.K28Q069.datum022.root Elkies28.K28Q069.datum023.root
    45038 45039 45040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum021 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum021 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum021 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum022 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum022 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum022 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum023 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum023 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum023 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141181) =
      [(45038, 2), (45039, 2), (45040, 2)])

/-- Fully split scalar CSR row 141182, above 547373. -/
theorem row_141182 : ordinaryPi (FullData.A.row (141182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 547373) := ⟨Elkies28.K28Q069.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141182 : Fin 149155) 547373
    Elkies28.K28Q069.datum024.translatedRoot Elkies28.K28Q069.datum025.translatedRoot Elkies28.K28Q069.datum026.translatedRoot
    Elkies28.K28Q069.datum024.exponent Elkies28.K28Q069.datum025.exponent Elkies28.K28Q069.datum026.exponent
    Elkies28.K28Q069.datum024.root Elkies28.K28Q069.datum025.root Elkies28.K28Q069.datum026.root
    45041 45042 45043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum024 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum024 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum024 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum025 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum025 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum025 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum026 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum026 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum026 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141182) =
      [(45041, 2), (45042, 2), (45043, 2)])

/-- Fully split scalar CSR row 141183, above 547643. -/
theorem row_141183 : ordinaryPi (FullData.A.row (141183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 547643) := ⟨Elkies28.K28Q069.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141183 : Fin 149155) 547643
    Elkies28.K28Q069.datum041.translatedRoot Elkies28.K28Q069.datum042.translatedRoot Elkies28.K28Q069.datum043.translatedRoot
    Elkies28.K28Q069.datum041.exponent Elkies28.K28Q069.datum042.exponent Elkies28.K28Q069.datum043.exponent
    Elkies28.K28Q069.datum041.root Elkies28.K28Q069.datum042.root Elkies28.K28Q069.datum043.root
    45058 45059 45060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum041 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum041 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum042 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum042 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum043 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum043 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum043 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141183) =
      [(45058, 2), (45059, 2), (45060, 2)])

/-- Fully split scalar CSR row 141184, above 547661. -/
theorem row_141184 : ordinaryPi (FullData.A.row (141184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 547661) := ⟨Elkies28.K28Q069.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141184 : Fin 149155) 547661
    Elkies28.K28Q069.datum044.translatedRoot Elkies28.K28Q069.datum045.translatedRoot Elkies28.K28Q069.datum046.translatedRoot
    Elkies28.K28Q069.datum044.exponent Elkies28.K28Q069.datum045.exponent Elkies28.K28Q069.datum046.exponent
    Elkies28.K28Q069.datum044.root Elkies28.K28Q069.datum045.root Elkies28.K28Q069.datum046.root
    45061 45062 45063
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum044 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum044 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum044 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum045 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum045 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum045 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum046 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum046 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum046 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45063, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141184) =
      [(45061, 2), (45062, 2), (45063, 2)])

/-- Fully split scalar CSR row 141185, above 547681. -/
theorem row_141185 : ordinaryPi (FullData.A.row (141185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 547681) := ⟨Elkies28.K28Q069.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141185 : Fin 149155) 547681
    Elkies28.K28Q069.datum048.translatedRoot Elkies28.K28Q069.datum049.translatedRoot Elkies28.K28Q069.datum050.translatedRoot
    Elkies28.K28Q069.datum048.exponent Elkies28.K28Q069.datum049.exponent Elkies28.K28Q069.datum050.exponent
    Elkies28.K28Q069.datum048.root Elkies28.K28Q069.datum049.root Elkies28.K28Q069.datum050.root
    45065 45066 45067
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum048 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum048 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum048 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum049 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum049 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum049 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum050 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum050 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum050 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45067, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141185) =
      [(45065, 2), (45066, 2), (45067, 2)])

/-- Fully split scalar CSR row 141186, above 547747. -/
theorem row_141186 : ordinaryPi (FullData.A.row (141186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 547747) := ⟨Elkies28.K28Q069.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141186 : Fin 149155) 547747
    Elkies28.K28Q069.datum053.translatedRoot Elkies28.K28Q069.datum054.translatedRoot Elkies28.K28Q069.datum055.translatedRoot
    Elkies28.K28Q069.datum053.exponent Elkies28.K28Q069.datum054.exponent Elkies28.K28Q069.datum055.exponent
    Elkies28.K28Q069.datum053.root Elkies28.K28Q069.datum054.root Elkies28.K28Q069.datum055.root
    45070 45071 45072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum053 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum053 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum053 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum054 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum054 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum054 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum055 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum055 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum055 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141186) =
      [(45070, 2), (45071, 2), (45072, 2)])

/-- Fully split scalar CSR row 141187, above 547753. -/
theorem row_141187 : ordinaryPi (FullData.A.row (141187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 547753) := ⟨Elkies28.K28Q069.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141187 : Fin 149155) 547753
    Elkies28.K28Q069.datum056.translatedRoot Elkies28.K28Q069.datum057.translatedRoot Elkies28.K28Q069.datum058.translatedRoot
    Elkies28.K28Q069.datum056.exponent Elkies28.K28Q069.datum057.exponent Elkies28.K28Q069.datum058.exponent
    Elkies28.K28Q069.datum056.root Elkies28.K28Q069.datum057.root Elkies28.K28Q069.datum058.root
    45073 45074 45075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum056 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum056 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum056 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum057 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum057 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum057 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum058 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum058 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141187) =
      [(45073, 2), (45074, 2), (45075, 2)])

/-- Fully split scalar CSR row 141188, above 547769. -/
theorem row_141188 : ordinaryPi (FullData.A.row (141188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 547769) := ⟨Elkies28.K28Q069.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141188 : Fin 149155) 547769
    Elkies28.K28Q069.datum060.translatedRoot Elkies28.K28Q069.datum061.translatedRoot Elkies28.K28Q069.datum062.translatedRoot
    Elkies28.K28Q069.datum060.exponent Elkies28.K28Q069.datum061.exponent Elkies28.K28Q069.datum062.exponent
    Elkies28.K28Q069.datum060.root Elkies28.K28Q069.datum061.root Elkies28.K28Q069.datum062.root
    45077 45078 45079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum060 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum060 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum060 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum061 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum061 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum061 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum062 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum062 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum062 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141188) =
      [(45077, 2), (45078, 2), (45079, 2)])

/-- Fully split scalar CSR row 141189, above 547951. -/
theorem row_141189 : ordinaryPi (FullData.A.row (141189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 547951) := ⟨Elkies28.K28Q069.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141189 : Fin 149155) 547951
    Elkies28.K28Q069.datum069.translatedRoot Elkies28.K28Q069.datum070.translatedRoot Elkies28.K28Q069.datum071.translatedRoot
    Elkies28.K28Q069.datum069.exponent Elkies28.K28Q069.datum070.exponent Elkies28.K28Q069.datum071.exponent
    Elkies28.K28Q069.datum069.root Elkies28.K28Q069.datum070.root Elkies28.K28Q069.datum071.root
    45086 45087 45088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum069 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum069 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum070 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum070 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum070 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum071 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum071 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum071 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141189) =
      [(45086, 2), (45087, 2), (45088, 2)])

/-- Fully split scalar CSR row 141190, above 548059. -/
theorem row_141190 : ordinaryPi (FullData.A.row (141190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 548059) := ⟨Elkies28.K28Q069.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141190 : Fin 149155) 548059
    Elkies28.K28Q069.datum074.translatedRoot Elkies28.K28Q069.datum075.translatedRoot Elkies28.K28Q069.datum076.translatedRoot
    Elkies28.K28Q069.datum074.exponent Elkies28.K28Q069.datum075.exponent Elkies28.K28Q069.datum076.exponent
    Elkies28.K28Q069.datum074.root Elkies28.K28Q069.datum075.root Elkies28.K28Q069.datum076.root
    45091 45092 45093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum074 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum074 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum075 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum075 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum075 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum076 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum076 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum076 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141190) =
      [(45091, 2), (45092, 2), (45093, 2)])

/-- Fully split scalar CSR row 141191, above 548243. -/
theorem row_141191 : ordinaryPi (FullData.A.row (141191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 548243) := ⟨Elkies28.K28Q069.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141191 : Fin 149155) 548243
    Elkies28.K28Q069.datum084.translatedRoot Elkies28.K28Q069.datum085.translatedRoot Elkies28.K28Q069.datum086.translatedRoot
    Elkies28.K28Q069.datum084.exponent Elkies28.K28Q069.datum085.exponent Elkies28.K28Q069.datum086.exponent
    Elkies28.K28Q069.datum084.root Elkies28.K28Q069.datum085.root Elkies28.K28Q069.datum086.root
    45101 45102 45103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum084 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum084 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum085 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum085 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum086 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum086 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum086 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141191) =
      [(45101, 2), (45102, 2), (45103, 2)])

/-- Fully split scalar CSR row 141192, above 548453. -/
theorem row_141192 : ordinaryPi (FullData.A.row (141192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 548453) := ⟨Elkies28.K28Q069.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141192 : Fin 149155) 548453
    Elkies28.K28Q069.datum095.translatedRoot Elkies28.K28Q069.datum096.translatedRoot Elkies28.K28Q069.datum097.translatedRoot
    Elkies28.K28Q069.datum095.exponent Elkies28.K28Q069.datum096.exponent Elkies28.K28Q069.datum097.exponent
    Elkies28.K28Q069.datum095.root Elkies28.K28Q069.datum096.root Elkies28.K28Q069.datum097.root
    45112 45113 45114
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum095 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum095 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum095 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum096 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum096 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum096 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum097 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum097 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum097 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45114, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141192) =
      [(45112, 2), (45113, 2), (45114, 2)])

/-- Fully split scalar CSR row 141193, above 548671. -/
theorem row_141193 : ordinaryPi (FullData.A.row (141193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 548671) := ⟨Elkies28.K28Q069.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141193 : Fin 149155) 548671
    Elkies28.K28Q069.datum108.translatedRoot Elkies28.K28Q069.datum109.translatedRoot Elkies28.K28Q069.datum110.translatedRoot
    Elkies28.K28Q069.datum108.exponent Elkies28.K28Q069.datum109.exponent Elkies28.K28Q069.datum110.exponent
    Elkies28.K28Q069.datum108.root Elkies28.K28Q069.datum109.root Elkies28.K28Q069.datum110.root
    45125 45126 45127
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum108 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum108 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum109 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum109 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum109 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum110 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum110 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum110 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45127, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141193) =
      [(45125, 2), (45126, 2), (45127, 2)])

/-- Fully split scalar CSR row 141194, above 548761. -/
theorem row_141194 : ordinaryPi (FullData.A.row (141194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 548761) := ⟨Elkies28.K28Q069.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141194 : Fin 149155) 548761
    Elkies28.K28Q069.datum112.translatedRoot Elkies28.K28Q069.datum113.translatedRoot Elkies28.K28Q069.datum114.translatedRoot
    Elkies28.K28Q069.datum112.exponent Elkies28.K28Q069.datum113.exponent Elkies28.K28Q069.datum114.exponent
    Elkies28.K28Q069.datum112.root Elkies28.K28Q069.datum113.root Elkies28.K28Q069.datum114.root
    45129 45130 45131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum112 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum112 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum113 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum113 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum113 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum114 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum114 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum114 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141194) =
      [(45129, 2), (45130, 2), (45131, 2)])

/-- Fully split scalar CSR row 141195, above 548791. -/
theorem row_141195 : ordinaryPi (FullData.A.row (141195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 548791) := ⟨Elkies28.K28Q069.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141195 : Fin 149155) 548791
    Elkies28.K28Q069.datum116.translatedRoot Elkies28.K28Q069.datum117.translatedRoot Elkies28.K28Q069.datum118.translatedRoot
    Elkies28.K28Q069.datum116.exponent Elkies28.K28Q069.datum117.exponent Elkies28.K28Q069.datum118.exponent
    Elkies28.K28Q069.datum116.root Elkies28.K28Q069.datum117.root Elkies28.K28Q069.datum118.root
    45133 45134 45135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum116 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum116 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum117 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum117 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum118 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum118 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum118 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141195) =
      [(45133, 2), (45134, 2), (45135, 2)])

/-- Fully split scalar CSR row 141196, above 548827. -/
theorem row_141196 : ordinaryPi (FullData.A.row (141196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 548827) := ⟨Elkies28.K28Q069.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141196 : Fin 149155) 548827
    Elkies28.K28Q069.datum119.translatedRoot Elkies28.K28Q069.datum120.translatedRoot Elkies28.K28Q069.datum121.translatedRoot
    Elkies28.K28Q069.datum119.exponent Elkies28.K28Q069.datum120.exponent Elkies28.K28Q069.datum121.exponent
    Elkies28.K28Q069.datum119.root Elkies28.K28Q069.datum120.root Elkies28.K28Q069.datum121.root
    45136 45137 45138
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum119 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum119 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum119 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum120 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum120 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum121 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum121 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45138, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141196) =
      [(45136, 2), (45137, 2), (45138, 2)])

/-- Fully split scalar CSR row 141197, above 549011. -/
theorem row_141197 : ordinaryPi (FullData.A.row (141197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 549011) := ⟨Elkies28.K28Q069.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141197 : Fin 149155) 549011
    Elkies28.K28Q069.datum131.translatedRoot Elkies28.K28Q069.datum132.translatedRoot Elkies28.K28Q069.datum133.translatedRoot
    Elkies28.K28Q069.datum131.exponent Elkies28.K28Q069.datum132.exponent Elkies28.K28Q069.datum133.exponent
    Elkies28.K28Q069.datum131.root Elkies28.K28Q069.datum132.root Elkies28.K28Q069.datum133.root
    45148 45149 45150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum131 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum131 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum132 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum132 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum133 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum133 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141197) =
      [(45148, 2), (45149, 2), (45150, 2)])

/-- Fully split scalar CSR row 141198, above 549149. -/
theorem row_141198 : ordinaryPi (FullData.A.row (141198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 549149) := ⟨Elkies28.K28Q069.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141198 : Fin 149155) 549149
    Elkies28.K28Q069.datum141.translatedRoot Elkies28.K28Q069.datum142.translatedRoot Elkies28.K28Q069.datum143.translatedRoot
    Elkies28.K28Q069.datum141.exponent Elkies28.K28Q069.datum142.exponent Elkies28.K28Q069.datum143.exponent
    Elkies28.K28Q069.datum141.root Elkies28.K28Q069.datum142.root Elkies28.K28Q069.datum143.root
    45158 45159 45160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum141 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum141 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum141 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum142 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum142 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum142 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum143 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum143 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum143 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141198) =
      [(45158, 2), (45159, 2), (45160, 2)])

/-- Fully split scalar CSR row 141199, above 549281. -/
theorem row_141199 : ordinaryPi (FullData.A.row (141199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 549281) := ⟨Elkies28.K28Q069.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141199 : Fin 149155) 549281
    Elkies28.K28Q069.datum152.translatedRoot Elkies28.K28Q069.datum153.translatedRoot Elkies28.K28Q069.datum154.translatedRoot
    Elkies28.K28Q069.datum152.exponent Elkies28.K28Q069.datum153.exponent Elkies28.K28Q069.datum154.exponent
    Elkies28.K28Q069.datum152.root Elkies28.K28Q069.datum153.root Elkies28.K28Q069.datum154.root
    45169 45170 45171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum152 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum152 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum152 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum153 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum153 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum153 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum154 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum154 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum154 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141199) =
      [(45169, 2), (45170, 2), (45171, 2)])

/-- Fully split scalar CSR row 141200, above 549331. -/
theorem row_141200 : ordinaryPi (FullData.A.row (141200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 549331) := ⟨Elkies28.K28Q069.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141200 : Fin 149155) 549331
    Elkies28.K28Q069.datum158.translatedRoot Elkies28.K28Q069.datum159.translatedRoot Elkies28.K28Q069.datum160.translatedRoot
    Elkies28.K28Q069.datum158.exponent Elkies28.K28Q069.datum159.exponent Elkies28.K28Q069.datum160.exponent
    Elkies28.K28Q069.datum158.root Elkies28.K28Q069.datum159.root Elkies28.K28Q069.datum160.root
    45175 45176 45177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum158 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum158 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum158 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum159 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum159 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum159 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum160 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum160 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141200) =
      [(45175, 2), (45176, 2), (45177, 2)])

/-- Fully split scalar CSR row 141201, above 549649. -/
theorem row_141201 : ordinaryPi (FullData.A.row (141201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 549649) := ⟨Elkies28.K28Q069.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141201 : Fin 149155) 549649
    Elkies28.K28Q069.datum177.translatedRoot Elkies28.K28Q069.datum178.translatedRoot Elkies28.K28Q069.datum179.translatedRoot
    Elkies28.K28Q069.datum177.exponent Elkies28.K28Q069.datum178.exponent Elkies28.K28Q069.datum179.exponent
    Elkies28.K28Q069.datum177.root Elkies28.K28Q069.datum178.root Elkies28.K28Q069.datum179.root
    45194 45195 45196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum177 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum177 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum177 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum178 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum178 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum179 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum179 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141201) =
      [(45194, 2), (45195, 2), (45196, 2)])

/-- Fully split scalar CSR row 141202, above 549691. -/
theorem row_141202 : ordinaryPi (FullData.A.row (141202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 549691) := ⟨Elkies28.K28Q069.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141202 : Fin 149155) 549691
    Elkies28.K28Q069.datum182.translatedRoot Elkies28.K28Q069.datum183.translatedRoot Elkies28.K28Q069.datum184.translatedRoot
    Elkies28.K28Q069.datum182.exponent Elkies28.K28Q069.datum183.exponent Elkies28.K28Q069.datum184.exponent
    Elkies28.K28Q069.datum182.root Elkies28.K28Q069.datum183.root Elkies28.K28Q069.datum184.root
    45199 45200 45201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum182 ∈ Elkies28.K28C225.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum182 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum182 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum183 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum183 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum183 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum184 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum184 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum184 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141202) =
      [(45199, 2), (45200, 2), (45201, 2)])

/-- Fully split scalar CSR row 141203, above 549733. -/
theorem row_141203 : ordinaryPi (FullData.A.row (141203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 549733) := ⟨Elkies28.K28Q069.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141203 : Fin 149155) 549733
    Elkies28.K28Q069.datum188.translatedRoot Elkies28.K28Q069.datum189.translatedRoot Elkies28.K28Q069.datum190.translatedRoot
    Elkies28.K28Q069.datum188.exponent Elkies28.K28Q069.datum189.exponent Elkies28.K28Q069.datum190.exponent
    Elkies28.K28Q069.datum188.root Elkies28.K28Q069.datum189.root Elkies28.K28Q069.datum190.root
    45205 45206 45207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum188 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum188 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum188 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum189 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum189 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum190 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum190 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141203) =
      [(45205, 2), (45206, 2), (45207, 2)])

/-- Fully split scalar CSR row 141204, above 549751. -/
theorem row_141204 : ordinaryPi (FullData.A.row (141204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 549751) := ⟨Elkies28.K28Q069.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141204 : Fin 149155) 549751
    Elkies28.K28Q069.datum193.translatedRoot Elkies28.K28Q069.datum194.translatedRoot Elkies28.K28Q069.datum195.translatedRoot
    Elkies28.K28Q069.datum193.exponent Elkies28.K28Q069.datum194.exponent Elkies28.K28Q069.datum195.exponent
    Elkies28.K28Q069.datum193.root Elkies28.K28Q069.datum194.root Elkies28.K28Q069.datum195.root
    45210 45211 45212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum193 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum193 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum193 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum194 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum194 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum195 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum195 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141204) =
      [(45210, 2), (45211, 2), (45212, 2)])

/-- Fully split scalar CSR row 141205, above 549877. -/
theorem row_141205 : ordinaryPi (FullData.A.row (141205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 549877) := ⟨Elkies28.K28Q069.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141205 : Fin 149155) 549877
    Elkies28.K28Q069.datum200.translatedRoot Elkies28.K28Q069.datum201.translatedRoot Elkies28.K28Q069.datum202.translatedRoot
    Elkies28.K28Q069.datum200.exponent Elkies28.K28Q069.datum201.exponent Elkies28.K28Q069.datum202.exponent
    Elkies28.K28Q069.datum200.root Elkies28.K28Q069.datum201.root Elkies28.K28Q069.datum202.root
    45217 45218 45219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum200 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum200 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum200 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum201 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum201 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum201 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum202 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum202 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141205) =
      [(45217, 2), (45218, 2), (45219, 2)])

/-- Fully split scalar CSR row 141206, above 549979. -/
theorem row_141206 : ordinaryPi (FullData.A.row (141206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 549979) := ⟨Elkies28.K28Q069.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141206 : Fin 149155) 549979
    Elkies28.K28Q069.datum207.translatedRoot Elkies28.K28Q069.datum208.translatedRoot Elkies28.K28Q069.datum209.translatedRoot
    Elkies28.K28Q069.datum207.exponent Elkies28.K28Q069.datum208.exponent Elkies28.K28Q069.datum209.exponent
    Elkies28.K28Q069.datum207.root Elkies28.K28Q069.datum208.root Elkies28.K28Q069.datum209.root
    45224 45225 45226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum207 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum207 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum208 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum208 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum209 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum209 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141206) =
      [(45224, 2), (45225, 2), (45226, 2)])

/-- Fully split scalar CSR row 141207, above 550127. -/
theorem row_141207 : ordinaryPi (FullData.A.row (141207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550127) := ⟨Elkies28.K28Q069.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141207 : Fin 149155) 550127
    Elkies28.K28Q069.datum215.translatedRoot Elkies28.K28Q069.datum216.translatedRoot Elkies28.K28Q069.datum217.translatedRoot
    Elkies28.K28Q069.datum215.exponent Elkies28.K28Q069.datum216.exponent Elkies28.K28Q069.datum217.exponent
    Elkies28.K28Q069.datum215.root Elkies28.K28Q069.datum216.root Elkies28.K28Q069.datum217.root
    45232 45233 45234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum215 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum215 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum216 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum216 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum217 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum217 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141207) =
      [(45232, 2), (45233, 2), (45234, 2)])

/-- Fully split scalar CSR row 141208, above 550139. -/
theorem row_141208 : ordinaryPi (FullData.A.row (141208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550139) := ⟨Elkies28.K28Q069.datum219.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141208 : Fin 149155) 550139
    Elkies28.K28Q069.datum219.translatedRoot Elkies28.K28Q069.datum220.translatedRoot Elkies28.K28Q069.datum221.translatedRoot
    Elkies28.K28Q069.datum219.exponent Elkies28.K28Q069.datum220.exponent Elkies28.K28Q069.datum221.exponent
    Elkies28.K28Q069.datum219.root Elkies28.K28Q069.datum220.root Elkies28.K28Q069.datum221.root
    45236 45237 45238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum219 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum219 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum220 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum220 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum220 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum221 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum221 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum221 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141208) =
      [(45236, 2), (45237, 2), (45238, 2)])

/-- Fully split scalar CSR row 141209, above 550169. -/
theorem row_141209 : ordinaryPi (FullData.A.row (141209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550169) := ⟨Elkies28.K28Q069.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141209 : Fin 149155) 550169
    Elkies28.K28Q069.datum222.translatedRoot Elkies28.K28Q069.datum223.translatedRoot Elkies28.K28Q069.datum224.translatedRoot
    Elkies28.K28Q069.datum222.exponent Elkies28.K28Q069.datum223.exponent Elkies28.K28Q069.datum224.exponent
    Elkies28.K28Q069.datum222.root Elkies28.K28Q069.datum223.root Elkies28.K28Q069.datum224.root
    45239 45240 45241
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum222 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum222 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum222 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum223 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum223 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum223 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum224 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum224 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45241, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141209) =
      [(45239, 2), (45240, 2), (45241, 2)])

/-- Fully split scalar CSR row 141210, above 550241. -/
theorem row_141210 : ordinaryPi (FullData.A.row (141210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550241) := ⟨Elkies28.K28Q069.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141210 : Fin 149155) 550241
    Elkies28.K28Q069.datum227.translatedRoot Elkies28.K28Q069.datum228.translatedRoot Elkies28.K28Q069.datum229.translatedRoot
    Elkies28.K28Q069.datum227.exponent Elkies28.K28Q069.datum228.exponent Elkies28.K28Q069.datum229.exponent
    Elkies28.K28Q069.datum227.root Elkies28.K28Q069.datum228.root Elkies28.K28Q069.datum229.root
    45244 45245 45246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum227 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum227 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum227 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum228 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum228 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum229 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum229 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum229 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141210) =
      [(45244, 2), (45245, 2), (45246, 2)])

/-- Fully split scalar CSR row 141211, above 550267. -/
theorem row_141211 : ordinaryPi (FullData.A.row (141211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550267) := ⟨Elkies28.K28Q069.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141211 : Fin 149155) 550267
    Elkies28.K28Q069.datum230.translatedRoot Elkies28.K28Q069.datum231.translatedRoot Elkies28.K28Q069.datum232.translatedRoot
    Elkies28.K28Q069.datum230.exponent Elkies28.K28Q069.datum231.exponent Elkies28.K28Q069.datum232.exponent
    Elkies28.K28Q069.datum230.root Elkies28.K28Q069.datum231.root Elkies28.K28Q069.datum232.root
    45247 45248 45249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum230 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum230 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum230 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum231 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum231 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum231 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum232 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum232 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum232 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141211) =
      [(45247, 2), (45248, 2), (45249, 2)])

/-- Fully split scalar CSR row 141212, above 550289. -/
theorem row_141212 : ordinaryPi (FullData.A.row (141212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550289) := ⟨Elkies28.K28Q069.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141212 : Fin 149155) 550289
    Elkies28.K28Q069.datum234.translatedRoot Elkies28.K28Q069.datum235.translatedRoot Elkies28.K28Q069.datum236.translatedRoot
    Elkies28.K28Q069.datum234.exponent Elkies28.K28Q069.datum235.exponent Elkies28.K28Q069.datum236.exponent
    Elkies28.K28Q069.datum234.root Elkies28.K28Q069.datum235.root Elkies28.K28Q069.datum236.root
    45251 45252 45253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum234 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum234 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum234 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum235 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum235 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum235 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum236 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum236 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141212) =
      [(45251, 2), (45252, 2), (45253, 2)])

/-- Fully split scalar CSR row 141213, above 550369. -/
theorem row_141213 : ordinaryPi (FullData.A.row (141213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550369) := ⟨Elkies28.K28Q069.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141213 : Fin 149155) 550369
    Elkies28.K28Q069.datum239.translatedRoot Elkies28.K28Q069.datum240.translatedRoot Elkies28.K28Q069.datum241.translatedRoot
    Elkies28.K28Q069.datum239.exponent Elkies28.K28Q069.datum240.exponent Elkies28.K28Q069.datum241.exponent
    Elkies28.K28Q069.datum239.root Elkies28.K28Q069.datum240.root Elkies28.K28Q069.datum241.root
    45256 45257 45258
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum239 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum239 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum240 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum240 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum240 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum241 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum241 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum241 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45258, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141213) =
      [(45256, 2), (45257, 2), (45258, 2)])

/-- Fully split scalar CSR row 141214, above 550471. -/
theorem row_141214 : ordinaryPi (FullData.A.row (141214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550471) := ⟨Elkies28.K28Q069.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141214 : Fin 149155) 550471
    Elkies28.K28Q069.datum246.translatedRoot Elkies28.K28Q069.datum247.translatedRoot Elkies28.K28Q069.datum248.translatedRoot
    Elkies28.K28Q069.datum246.exponent Elkies28.K28Q069.datum247.exponent Elkies28.K28Q069.datum248.exponent
    Elkies28.K28Q069.datum246.root Elkies28.K28Q069.datum247.root Elkies28.K28Q069.datum248.root
    45263 45264 45265
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum246 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum246 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum247 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum247 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum248 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum248 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum248 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45265, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141214) =
      [(45263, 2), (45264, 2), (45265, 2)])

/-- Fully split scalar CSR row 141215, above 550553. -/
theorem row_141215 : ordinaryPi (FullData.A.row (141215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550553) := ⟨Elkies28.K28Q069.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141215 : Fin 149155) 550553
    Elkies28.K28Q069.datum250.translatedRoot Elkies28.K28Q069.datum251.translatedRoot Elkies28.K28Q069.datum252.translatedRoot
    Elkies28.K28Q069.datum250.exponent Elkies28.K28Q069.datum251.exponent Elkies28.K28Q069.datum252.exponent
    Elkies28.K28Q069.datum250.root Elkies28.K28Q069.datum251.root Elkies28.K28Q069.datum252.root
    45267 45268 45269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum250 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum250 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum251 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum251 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum251 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum252 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum252 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum252 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141215) =
      [(45267, 2), (45268, 2), (45269, 2)])

/-- Fully split scalar CSR row 141216, above 550637. -/
theorem row_141216 : ordinaryPi (FullData.A.row (141216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550637) := ⟨Elkies28.K28Q069.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141216 : Fin 149155) 550637
    Elkies28.K28Q069.datum255.translatedRoot Elkies28.K28Q069.datum256.translatedRoot Elkies28.K28Q069.datum257.translatedRoot
    Elkies28.K28Q069.datum255.exponent Elkies28.K28Q069.datum256.exponent Elkies28.K28Q069.datum257.exponent
    Elkies28.K28Q069.datum255.root Elkies28.K28Q069.datum256.root Elkies28.K28Q069.datum257.root
    45272 45273 45274
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum255 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum255 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum256 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum256 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum257 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum257 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45274, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141216) =
      [(45272, 2), (45273, 2), (45274, 2)])

/-- Fully split scalar CSR row 141217, above 550657. -/
theorem row_141217 : ordinaryPi (FullData.A.row (141217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550657) := ⟨Elkies28.K28Q069.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141217 : Fin 149155) 550657
    Elkies28.K28Q069.datum258.translatedRoot Elkies28.K28Q069.datum259.translatedRoot Elkies28.K28Q069.datum260.translatedRoot
    Elkies28.K28Q069.datum258.exponent Elkies28.K28Q069.datum259.exponent Elkies28.K28Q069.datum260.exponent
    Elkies28.K28Q069.datum258.root Elkies28.K28Q069.datum259.root Elkies28.K28Q069.datum260.root
    45275 45276 45277
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum258 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum258 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum259 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum259 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum259 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum260 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum260 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum260 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45277, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141217) =
      [(45275, 2), (45276, 2), (45277, 2)])

/-- Fully split scalar CSR row 141218, above 550691. -/
theorem row_141218 : ordinaryPi (FullData.A.row (141218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550691) := ⟨Elkies28.K28Q069.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141218 : Fin 149155) 550691
    Elkies28.K28Q069.datum264.translatedRoot Elkies28.K28Q069.datum265.translatedRoot Elkies28.K28Q069.datum266.translatedRoot
    Elkies28.K28Q069.datum264.exponent Elkies28.K28Q069.datum265.exponent Elkies28.K28Q069.datum266.exponent
    Elkies28.K28Q069.datum264.root Elkies28.K28Q069.datum265.root Elkies28.K28Q069.datum266.root
    45281 45282 45283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum264 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum264 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum264 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum265 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum265 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum265 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum266 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum266 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141218) =
      [(45281, 2), (45282, 2), (45283, 2)])

/-- Fully split scalar CSR row 141219, above 550757. -/
theorem row_141219 : ordinaryPi (FullData.A.row (141219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550757) := ⟨Elkies28.K28Q069.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141219 : Fin 149155) 550757
    Elkies28.K28Q069.datum271.translatedRoot Elkies28.K28Q069.datum272.translatedRoot Elkies28.K28Q069.datum273.translatedRoot
    Elkies28.K28Q069.datum271.exponent Elkies28.K28Q069.datum272.exponent Elkies28.K28Q069.datum273.exponent
    Elkies28.K28Q069.datum271.root Elkies28.K28Q069.datum272.root Elkies28.K28Q069.datum273.root
    45288 45289 45290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum271 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum271 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum271 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum272 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum272 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum272 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum273 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum273 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141219) =
      [(45288, 2), (45289, 2), (45290, 2)])

/-- Fully split scalar CSR row 141220, above 550763. -/
theorem row_141220 : ordinaryPi (FullData.A.row (141220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 550763) := ⟨Elkies28.K28Q069.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141220 : Fin 149155) 550763
    Elkies28.K28Q069.datum274.translatedRoot Elkies28.K28Q069.datum275.translatedRoot Elkies28.K28Q069.datum276.translatedRoot
    Elkies28.K28Q069.datum274.exponent Elkies28.K28Q069.datum275.exponent Elkies28.K28Q069.datum276.exponent
    Elkies28.K28Q069.datum274.root Elkies28.K28Q069.datum275.root Elkies28.K28Q069.datum276.root
    45291 45292 45293
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum274 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum274 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum275 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum275 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum276 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum276 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45293, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141220) =
      [(45291, 2), (45292, 2), (45293, 2)])

/-- Fully split scalar CSR row 141221, above 551003. -/
theorem row_141221 : ordinaryPi (FullData.A.row (141221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 551003) := ⟨Elkies28.K28Q069.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141221 : Fin 149155) 551003
    Elkies28.K28Q069.datum289.translatedRoot Elkies28.K28Q069.datum290.translatedRoot Elkies28.K28Q069.datum291.translatedRoot
    Elkies28.K28Q069.datum289.exponent Elkies28.K28Q069.datum290.exponent Elkies28.K28Q069.datum291.exponent
    Elkies28.K28Q069.datum289.root Elkies28.K28Q069.datum290.root Elkies28.K28Q069.datum291.root
    45306 45307 45308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum289 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum289 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum289 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum290 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum290 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum290 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum291 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum291 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141221) =
      [(45306, 2), (45307, 2), (45308, 2)])

/-- Fully split scalar CSR row 141222, above 551063. -/
theorem row_141222 : ordinaryPi (FullData.A.row (141222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 551063) := ⟨Elkies28.K28Q069.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141222 : Fin 149155) 551063
    Elkies28.K28Q069.datum294.translatedRoot Elkies28.K28Q069.datum295.translatedRoot Elkies28.K28Q069.datum296.translatedRoot
    Elkies28.K28Q069.datum294.exponent Elkies28.K28Q069.datum295.exponent Elkies28.K28Q069.datum296.exponent
    Elkies28.K28Q069.datum294.root Elkies28.K28Q069.datum295.root Elkies28.K28Q069.datum296.root
    45311 45312 45313
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum294 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum294 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum294 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum295 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum295 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum295 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum296 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum296 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum296 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45313, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141222) =
      [(45311, 2), (45312, 2), (45313, 2)])

/-- Fully split scalar CSR row 141223, above 551197. -/
theorem row_141223 : ordinaryPi (FullData.A.row (141223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 551197) := ⟨Elkies28.K28Q069.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141223 : Fin 149155) 551197
    Elkies28.K28Q069.datum304.translatedRoot Elkies28.K28Q069.datum305.translatedRoot Elkies28.K28Q069.datum306.translatedRoot
    Elkies28.K28Q069.datum304.exponent Elkies28.K28Q069.datum305.exponent Elkies28.K28Q069.datum306.exponent
    Elkies28.K28Q069.datum304.root Elkies28.K28Q069.datum305.root Elkies28.K28Q069.datum306.root
    45321 45322 45323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum304 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum304 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum305 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum305 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum306 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum306 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141223) =
      [(45321, 2), (45322, 2), (45323, 2)])

/-- Fully split scalar CSR row 141224, above 551207. -/
theorem row_141224 : ordinaryPi (FullData.A.row (141224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 551207) := ⟨Elkies28.K28Q069.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141224 : Fin 149155) 551207
    Elkies28.K28Q069.datum307.translatedRoot Elkies28.K28Q069.datum308.translatedRoot Elkies28.K28Q069.datum309.translatedRoot
    Elkies28.K28Q069.datum307.exponent Elkies28.K28Q069.datum308.exponent Elkies28.K28Q069.datum309.exponent
    Elkies28.K28Q069.datum307.root Elkies28.K28Q069.datum308.root Elkies28.K28Q069.datum309.root
    45324 45325 45326
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum307 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum307 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum308 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum308 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum309 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum309 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45326, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141224) =
      [(45324, 2), (45325, 2), (45326, 2)])

/-- Fully split scalar CSR row 141225, above 551461. -/
theorem row_141225 : ordinaryPi (FullData.A.row (141225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 551461) := ⟨Elkies28.K28Q069.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141225 : Fin 149155) 551461
    Elkies28.K28Q069.datum320.translatedRoot Elkies28.K28Q069.datum321.translatedRoot Elkies28.K28Q069.datum322.translatedRoot
    Elkies28.K28Q069.datum320.exponent Elkies28.K28Q069.datum321.exponent Elkies28.K28Q069.datum322.exponent
    Elkies28.K28Q069.datum320.root Elkies28.K28Q069.datum321.root Elkies28.K28Q069.datum322.root
    45337 45338 45339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum320 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum320 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum321 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum321 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum321 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum322 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum322 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum322 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141225) =
      [(45337, 2), (45338, 2), (45339, 2)])

/-- Fully split scalar CSR row 141226, above 551653. -/
theorem row_141226 : ordinaryPi (FullData.A.row (141226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 551653) := ⟨Elkies28.K28Q069.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141226 : Fin 149155) 551653
    Elkies28.K28Q069.datum330.translatedRoot Elkies28.K28Q069.datum331.translatedRoot Elkies28.K28Q069.datum332.translatedRoot
    Elkies28.K28Q069.datum330.exponent Elkies28.K28Q069.datum331.exponent Elkies28.K28Q069.datum332.exponent
    Elkies28.K28Q069.datum330.root Elkies28.K28Q069.datum331.root Elkies28.K28Q069.datum332.root
    45347 45348 45349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum330 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum330 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum331 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum331 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum332 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum332 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141226) =
      [(45347, 2), (45348, 2), (45349, 2)])

/-- Fully split scalar CSR row 141227, above 551659. -/
theorem row_141227 : ordinaryPi (FullData.A.row (141227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 551659) := ⟨Elkies28.K28Q069.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141227 : Fin 149155) 551659
    Elkies28.K28Q069.datum333.translatedRoot Elkies28.K28Q069.datum334.translatedRoot Elkies28.K28Q069.datum335.translatedRoot
    Elkies28.K28Q069.datum333.exponent Elkies28.K28Q069.datum334.exponent Elkies28.K28Q069.datum335.exponent
    Elkies28.K28Q069.datum333.root Elkies28.K28Q069.datum334.root Elkies28.K28Q069.datum335.root
    45350 45351 45352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum333 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum333 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum333 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum334 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum334 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum334 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum335 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum335 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum335 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141227) =
      [(45350, 2), (45351, 2), (45352, 2)])

/-- Fully split scalar CSR row 141228, above 551773. -/
theorem row_141228 : ordinaryPi (FullData.A.row (141228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 551773) := ⟨Elkies28.K28Q069.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141228 : Fin 149155) 551773
    Elkies28.K28Q069.datum347.translatedRoot Elkies28.K28Q069.datum348.translatedRoot Elkies28.K28Q069.datum349.translatedRoot
    Elkies28.K28Q069.datum347.exponent Elkies28.K28Q069.datum348.exponent Elkies28.K28Q069.datum349.exponent
    Elkies28.K28Q069.datum347.root Elkies28.K28Q069.datum348.root Elkies28.K28Q069.datum349.root
    45364 45365 45366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum347 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum347 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum347 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum348 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum348 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum349 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum349 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141228) =
      [(45364, 2), (45365, 2), (45366, 2)])

/-- Fully split scalar CSR row 141229, above 551909. -/
theorem row_141229 : ordinaryPi (FullData.A.row (141229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 551909) := ⟨Elkies28.K28Q069.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141229 : Fin 149155) 551909
    Elkies28.K28Q069.datum352.translatedRoot Elkies28.K28Q069.datum353.translatedRoot Elkies28.K28Q069.datum354.translatedRoot
    Elkies28.K28Q069.datum352.exponent Elkies28.K28Q069.datum353.exponent Elkies28.K28Q069.datum354.exponent
    Elkies28.K28Q069.datum352.root Elkies28.K28Q069.datum353.root Elkies28.K28Q069.datum354.root
    45369 45370 45371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum352 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum352 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum352 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum353 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum353 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum354 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum354 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141229) =
      [(45369, 2), (45370, 2), (45371, 2)])

/-- Fully split scalar CSR row 141230, above 552011. -/
theorem row_141230 : ordinaryPi (FullData.A.row (141230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 552011) := ⟨Elkies28.K28Q069.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141230 : Fin 149155) 552011
    Elkies28.K28Q069.datum358.translatedRoot Elkies28.K28Q069.datum359.translatedRoot Elkies28.K28Q069.datum360.translatedRoot
    Elkies28.K28Q069.datum358.exponent Elkies28.K28Q069.datum359.exponent Elkies28.K28Q069.datum360.exponent
    Elkies28.K28Q069.datum358.root Elkies28.K28Q069.datum359.root Elkies28.K28Q069.datum360.root
    45375 45376 45377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum358 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum358 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum358 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum359 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum359 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum359 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum360 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum360 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum360 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141230) =
      [(45375, 2), (45376, 2), (45377, 2)])

/-- Fully split scalar CSR row 141231, above 552053. -/
theorem row_141231 : ordinaryPi (FullData.A.row (141231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 552053) := ⟨Elkies28.K28Q069.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141231 : Fin 149155) 552053
    Elkies28.K28Q069.datum364.translatedRoot Elkies28.K28Q069.datum365.translatedRoot Elkies28.K28Q069.datum366.translatedRoot
    Elkies28.K28Q069.datum364.exponent Elkies28.K28Q069.datum365.exponent Elkies28.K28Q069.datum366.exponent
    Elkies28.K28Q069.datum364.root Elkies28.K28Q069.datum365.root Elkies28.K28Q069.datum366.root
    45381 45382 45383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum364 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum364 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum365 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum365 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum366 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum366 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum366 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141231) =
      [(45381, 2), (45382, 2), (45383, 2)])

/-- Fully split scalar CSR row 141232, above 552259. -/
theorem row_141232 : ordinaryPi (FullData.A.row (141232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 552259) := ⟨Elkies28.K28Q069.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141232 : Fin 149155) 552259
    Elkies28.K28Q069.datum375.translatedRoot Elkies28.K28Q069.datum376.translatedRoot Elkies28.K28Q069.datum377.translatedRoot
    Elkies28.K28Q069.datum375.exponent Elkies28.K28Q069.datum376.exponent Elkies28.K28Q069.datum377.exponent
    Elkies28.K28Q069.datum375.root Elkies28.K28Q069.datum376.root Elkies28.K28Q069.datum377.root
    45392 45393 45394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum375 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum375 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum376 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum376 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum376 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum377 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum377 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum377 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141232) =
      [(45392, 2), (45393, 2), (45394, 2)])

/-- Fully split scalar CSR row 141233, above 552271. -/
theorem row_141233 : ordinaryPi (FullData.A.row (141233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 552271) := ⟨Elkies28.K28Q069.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141233 : Fin 149155) 552271
    Elkies28.K28Q069.datum379.translatedRoot Elkies28.K28Q069.datum380.translatedRoot Elkies28.K28Q069.datum381.translatedRoot
    Elkies28.K28Q069.datum379.exponent Elkies28.K28Q069.datum380.exponent Elkies28.K28Q069.datum381.exponent
    Elkies28.K28Q069.datum379.root Elkies28.K28Q069.datum380.root Elkies28.K28Q069.datum381.root
    45396 45397 45398
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum379 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum379 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum379 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum380 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum380 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum380 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum381 ∈ Elkies28.K28C226.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum381 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum381 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45398, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141233) =
      [(45396, 2), (45397, 2), (45398, 2)])

/-- Fully split scalar CSR row 141234, above 552301. -/
theorem row_141234 : ordinaryPi (FullData.A.row (141234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 552301) := ⟨Elkies28.K28Q069.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141234 : Fin 149155) 552301
    Elkies28.K28Q069.datum383.translatedRoot Elkies28.K28Q069.datum384.translatedRoot Elkies28.K28Q069.datum385.translatedRoot
    Elkies28.K28Q069.datum383.exponent Elkies28.K28Q069.datum384.exponent Elkies28.K28Q069.datum385.exponent
    Elkies28.K28Q069.datum383.root Elkies28.K28Q069.datum384.root Elkies28.K28Q069.datum385.root
    45400 45401 45402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum383 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum383 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum383 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum384 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum384 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum385 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum385 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum385 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141234) =
      [(45400, 2), (45401, 2), (45402, 2)])

/-- Fully split scalar CSR row 141235, above 552379. -/
theorem row_141235 : ordinaryPi (FullData.A.row (141235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 552379) := ⟨Elkies28.K28Q069.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141235 : Fin 149155) 552379
    Elkies28.K28Q069.datum389.translatedRoot Elkies28.K28Q069.datum390.translatedRoot Elkies28.K28Q069.datum391.translatedRoot
    Elkies28.K28Q069.datum389.exponent Elkies28.K28Q069.datum390.exponent Elkies28.K28Q069.datum391.exponent
    Elkies28.K28Q069.datum389.root Elkies28.K28Q069.datum390.root Elkies28.K28Q069.datum391.root
    45406 45407 45408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum389 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum389 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum389 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum390 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum390 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum391 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum391 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141235) =
      [(45406, 2), (45407, 2), (45408, 2)])

/-- Fully split scalar CSR row 141236, above 552523. -/
theorem row_141236 : ordinaryPi (FullData.A.row (141236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 552523) := ⟨Elkies28.K28Q069.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141236 : Fin 149155) 552523
    Elkies28.K28Q069.datum396.translatedRoot Elkies28.K28Q069.datum397.translatedRoot Elkies28.K28Q069.datum398.translatedRoot
    Elkies28.K28Q069.datum396.exponent Elkies28.K28Q069.datum397.exponent Elkies28.K28Q069.datum398.exponent
    Elkies28.K28Q069.datum396.root Elkies28.K28Q069.datum397.root Elkies28.K28Q069.datum398.root
    45413 45414 45415
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum396 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum396 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum396 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum397 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum397 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum397 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum398 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum398 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum398 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q069.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45415, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141236) =
      [(45413, 2), (45414, 2), (45415, 2)])

/-- Fully split scalar CSR row 141237, above 552709. -/
theorem row_141237 : ordinaryPi (FullData.A.row (141237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 552709) := ⟨Elkies28.K28Q070.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141237 : Fin 149155) 552709
    Elkies28.K28Q070.datum005.translatedRoot Elkies28.K28Q070.datum006.translatedRoot Elkies28.K28Q070.datum007.translatedRoot
    Elkies28.K28Q070.datum005.exponent Elkies28.K28Q070.datum006.exponent Elkies28.K28Q070.datum007.exponent
    Elkies28.K28Q070.datum005.root Elkies28.K28Q070.datum006.root Elkies28.K28Q070.datum007.root
    45422 45423 45424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum005 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum005 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum005 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum006 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum006 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum006 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum007 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum007 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum007 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141237) =
      [(45422, 2), (45423, 2), (45424, 2)])

/-- Fully split scalar CSR row 141238, above 552749. -/
theorem row_141238 : ordinaryPi (FullData.A.row (141238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 552749) := ⟨Elkies28.K28Q070.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141238 : Fin 149155) 552749
    Elkies28.K28Q070.datum008.translatedRoot Elkies28.K28Q070.datum009.translatedRoot Elkies28.K28Q070.datum010.translatedRoot
    Elkies28.K28Q070.datum008.exponent Elkies28.K28Q070.datum009.exponent Elkies28.K28Q070.datum010.exponent
    Elkies28.K28Q070.datum008.root Elkies28.K28Q070.datum009.root Elkies28.K28Q070.datum010.root
    45425 45426 45427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum008 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum008 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum008 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum009 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum009 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum009 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum010 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum010 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum010 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141238) =
      [(45425, 2), (45426, 2), (45427, 2)])

/-- Fully split scalar CSR row 141239, above 552787. -/
theorem row_141239 : ordinaryPi (FullData.A.row (141239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 552787) := ⟨Elkies28.K28Q070.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141239 : Fin 149155) 552787
    Elkies28.K28Q070.datum012.translatedRoot Elkies28.K28Q070.datum013.translatedRoot Elkies28.K28Q070.datum014.translatedRoot
    Elkies28.K28Q070.datum012.exponent Elkies28.K28Q070.datum013.exponent Elkies28.K28Q070.datum014.exponent
    Elkies28.K28Q070.datum012.root Elkies28.K28Q070.datum013.root Elkies28.K28Q070.datum014.root
    45429 45430 45431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum012 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum012 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum012 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum013 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum013 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum013 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum014 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum014 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum014 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141239) =
      [(45429, 2), (45430, 2), (45431, 2)])

/-- Fully split scalar CSR row 141240, above 552883. -/
theorem row_141240 : ordinaryPi (FullData.A.row (141240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 552883) := ⟨Elkies28.K28Q070.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141240 : Fin 149155) 552883
    Elkies28.K28Q070.datum019.translatedRoot Elkies28.K28Q070.datum020.translatedRoot Elkies28.K28Q070.datum021.translatedRoot
    Elkies28.K28Q070.datum019.exponent Elkies28.K28Q070.datum020.exponent Elkies28.K28Q070.datum021.exponent
    Elkies28.K28Q070.datum019.root Elkies28.K28Q070.datum020.root Elkies28.K28Q070.datum021.root
    45436 45437 45438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum019 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum019 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum020 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum020 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum021 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum021 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum021 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141240) =
      [(45436, 2), (45437, 2), (45438, 2)])

/-- Fully split scalar CSR row 141241, above 552991. -/
theorem row_141241 : ordinaryPi (FullData.A.row (141241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 552991) := ⟨Elkies28.K28Q070.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141241 : Fin 149155) 552991
    Elkies28.K28Q070.datum026.translatedRoot Elkies28.K28Q070.datum027.translatedRoot Elkies28.K28Q070.datum028.translatedRoot
    Elkies28.K28Q070.datum026.exponent Elkies28.K28Q070.datum027.exponent Elkies28.K28Q070.datum028.exponent
    Elkies28.K28Q070.datum026.root Elkies28.K28Q070.datum027.root Elkies28.K28Q070.datum028.root
    45443 45444 45445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum026 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum026 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum026 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum027 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum027 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum027 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum028 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum028 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum028 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141241) =
      [(45443, 2), (45444, 2), (45445, 2)])

/-- Fully split scalar CSR row 141242, above 553207. -/
theorem row_141242 : ordinaryPi (FullData.A.row (141242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 553207) := ⟨Elkies28.K28Q070.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141242 : Fin 149155) 553207
    Elkies28.K28Q070.datum039.translatedRoot Elkies28.K28Q070.datum040.translatedRoot Elkies28.K28Q070.datum041.translatedRoot
    Elkies28.K28Q070.datum039.exponent Elkies28.K28Q070.datum040.exponent Elkies28.K28Q070.datum041.exponent
    Elkies28.K28Q070.datum039.root Elkies28.K28Q070.datum040.root Elkies28.K28Q070.datum041.root
    45456 45457 45458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum039 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum039 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum039 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum040 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum040 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum040 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum041 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum041 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141242) =
      [(45456, 2), (45457, 2), (45458, 2)])

/-- Fully split scalar CSR row 141243, above 553279. -/
theorem row_141243 : ordinaryPi (FullData.A.row (141243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 553279) := ⟨Elkies28.K28Q070.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141243 : Fin 149155) 553279
    Elkies28.K28Q070.datum045.translatedRoot Elkies28.K28Q070.datum046.translatedRoot Elkies28.K28Q070.datum047.translatedRoot
    Elkies28.K28Q070.datum045.exponent Elkies28.K28Q070.datum046.exponent Elkies28.K28Q070.datum047.exponent
    Elkies28.K28Q070.datum045.root Elkies28.K28Q070.datum046.root Elkies28.K28Q070.datum047.root
    45462 45463 45464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum045 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum045 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum045 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum046 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum046 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum046 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum047 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum047 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141243) =
      [(45462, 2), (45463, 2), (45464, 2)])

/-- Fully split scalar CSR row 141244, above 553363. -/
theorem row_141244 : ordinaryPi (FullData.A.row (141244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 553363) := ⟨Elkies28.K28Q070.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141244 : Fin 149155) 553363
    Elkies28.K28Q070.datum048.translatedRoot Elkies28.K28Q070.datum049.translatedRoot Elkies28.K28Q070.datum050.translatedRoot
    Elkies28.K28Q070.datum048.exponent Elkies28.K28Q070.datum049.exponent Elkies28.K28Q070.datum050.exponent
    Elkies28.K28Q070.datum048.root Elkies28.K28Q070.datum049.root Elkies28.K28Q070.datum050.root
    45465 45466 45467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum048 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum048 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum048 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum049 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum049 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum049 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum050 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum050 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum050 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141244) =
      [(45465, 2), (45466, 2), (45467, 2)])

/-- Fully split scalar CSR row 141245, above 553369. -/
theorem row_141245 : ordinaryPi (FullData.A.row (141245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 553369) := ⟨Elkies28.K28Q070.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141245 : Fin 149155) 553369
    Elkies28.K28Q070.datum051.translatedRoot Elkies28.K28Q070.datum052.translatedRoot Elkies28.K28Q070.datum053.translatedRoot
    Elkies28.K28Q070.datum051.exponent Elkies28.K28Q070.datum052.exponent Elkies28.K28Q070.datum053.exponent
    Elkies28.K28Q070.datum051.root Elkies28.K28Q070.datum052.root Elkies28.K28Q070.datum053.root
    45468 45469 45470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum051 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum051 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum051 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum052 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum052 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum052 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum053 ∈ Elkies28.K28C227.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum053 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum053 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q070.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨45470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141245) =
      [(45468, 2), (45469, 2), (45470, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
