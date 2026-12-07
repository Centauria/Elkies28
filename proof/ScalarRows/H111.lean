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
/-- Fully split scalar CSR row 144746, above 838553. -/
theorem row_144746 : ordinaryPi (FullData.A.row (144746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838553) := ⟨Elkies28.K28Z019.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144746 : Fin 149155) 838553
    Elkies28.K28Z019.datum194.translatedRoot Elkies28.K28Z019.datum195.translatedRoot Elkies28.K28Z019.datum196.translatedRoot
    Elkies28.K28Z019.datum194.exponent Elkies28.K28Z019.datum195.exponent Elkies28.K28Z019.datum196.exponent
    Elkies28.K28Z019.datum194.root Elkies28.K28Z019.datum195.root Elkies28.K28Z019.datum196.root
    66611 66612 66613
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum194 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum194 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum194 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum195 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum195 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum195 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum196 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum196 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum196 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66613, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144746) =
      [(66611, 2), (66612, 2), (66613, 2)])

/-- Fully split scalar CSR row 144747, above 838657. -/
theorem row_144747 : ordinaryPi (FullData.A.row (144747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838657) := ⟨Elkies28.K28Z019.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144747 : Fin 149155) 838657
    Elkies28.K28Z019.datum202.translatedRoot Elkies28.K28Z019.datum203.translatedRoot Elkies28.K28Z019.datum204.translatedRoot
    Elkies28.K28Z019.datum202.exponent Elkies28.K28Z019.datum203.exponent Elkies28.K28Z019.datum204.exponent
    Elkies28.K28Z019.datum202.root Elkies28.K28Z019.datum203.root Elkies28.K28Z019.datum204.root
    66619 66620 66621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum202 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum202 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum202 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum203 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum203 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum203 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum204 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum204 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum204 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144747) =
      [(66619, 2), (66620, 2), (66621, 2)])

/-- Fully split scalar CSR row 144748, above 838769. -/
theorem row_144748 : ordinaryPi (FullData.A.row (144748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838769) := ⟨Elkies28.K28Z019.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144748 : Fin 149155) 838769
    Elkies28.K28Z019.datum207.translatedRoot Elkies28.K28Z019.datum208.translatedRoot Elkies28.K28Z019.datum209.translatedRoot
    Elkies28.K28Z019.datum207.exponent Elkies28.K28Z019.datum208.exponent Elkies28.K28Z019.datum209.exponent
    Elkies28.K28Z019.datum207.root Elkies28.K28Z019.datum208.root Elkies28.K28Z019.datum209.root
    66624 66625 66626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum207 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum207 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum207 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum208 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum208 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum208 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum209 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum209 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum209 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144748) =
      [(66624, 2), (66625, 2), (66626, 2)])

/-- Fully split scalar CSR row 144749, above 838807. -/
theorem row_144749 : ordinaryPi (FullData.A.row (144749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838807) := ⟨Elkies28.K28Z019.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144749 : Fin 149155) 838807
    Elkies28.K28Z019.datum212.translatedRoot Elkies28.K28Z019.datum213.translatedRoot Elkies28.K28Z019.datum214.translatedRoot
    Elkies28.K28Z019.datum212.exponent Elkies28.K28Z019.datum213.exponent Elkies28.K28Z019.datum214.exponent
    Elkies28.K28Z019.datum212.root Elkies28.K28Z019.datum213.root Elkies28.K28Z019.datum214.root
    66629 66630 66631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum212 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum212 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum212 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum213 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum213 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum213 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum214 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum214 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum214 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144749) =
      [(66629, 2), (66630, 2), (66631, 2)])

/-- Fully split scalar CSR row 144750, above 838837. -/
theorem row_144750 : ordinaryPi (FullData.A.row (144750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838837) := ⟨Elkies28.K28Z019.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144750 : Fin 149155) 838837
    Elkies28.K28Z019.datum216.translatedRoot Elkies28.K28Z019.datum217.translatedRoot Elkies28.K28Z019.datum218.translatedRoot
    Elkies28.K28Z019.datum216.exponent Elkies28.K28Z019.datum217.exponent Elkies28.K28Z019.datum218.exponent
    Elkies28.K28Z019.datum216.root Elkies28.K28Z019.datum217.root Elkies28.K28Z019.datum218.root
    66633 66634 66635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum216 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum216 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum216 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum217 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum217 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum217 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum218 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum218 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum218 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144750) =
      [(66633, 2), (66634, 2), (66635, 2)])

/-- Fully split scalar CSR row 144751, above 838919. -/
theorem row_144751 : ordinaryPi (FullData.A.row (144751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838919) := ⟨Elkies28.K28Z019.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144751 : Fin 149155) 838919
    Elkies28.K28Z019.datum222.translatedRoot Elkies28.K28Z019.datum223.translatedRoot Elkies28.K28Z019.datum224.translatedRoot
    Elkies28.K28Z019.datum222.exponent Elkies28.K28Z019.datum223.exponent Elkies28.K28Z019.datum224.exponent
    Elkies28.K28Z019.datum222.root Elkies28.K28Z019.datum223.root Elkies28.K28Z019.datum224.root
    66639 66640 66641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum222 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum222 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum222 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum223 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum223 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum223 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum224 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum224 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum224 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144751) =
      [(66639, 2), (66640, 2), (66641, 2)])

/-- Fully split scalar CSR row 144752, above 838931. -/
theorem row_144752 : ordinaryPi (FullData.A.row (144752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838931) := ⟨Elkies28.K28Z019.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144752 : Fin 149155) 838931
    Elkies28.K28Z019.datum226.translatedRoot Elkies28.K28Z019.datum227.translatedRoot Elkies28.K28Z019.datum228.translatedRoot
    Elkies28.K28Z019.datum226.exponent Elkies28.K28Z019.datum227.exponent Elkies28.K28Z019.datum228.exponent
    Elkies28.K28Z019.datum226.root Elkies28.K28Z019.datum227.root Elkies28.K28Z019.datum228.root
    66643 66644 66645
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum226 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum226 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum226 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum227 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum227 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum227 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum228 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum228 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum228 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66645, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144752) =
      [(66643, 2), (66644, 2), (66645, 2)])

/-- Fully split scalar CSR row 144753, above 838969. -/
theorem row_144753 : ordinaryPi (FullData.A.row (144753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838969) := ⟨Elkies28.K28Z019.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144753 : Fin 149155) 838969
    Elkies28.K28Z019.datum233.translatedRoot Elkies28.K28Z019.datum234.translatedRoot Elkies28.K28Z019.datum235.translatedRoot
    Elkies28.K28Z019.datum233.exponent Elkies28.K28Z019.datum234.exponent Elkies28.K28Z019.datum235.exponent
    Elkies28.K28Z019.datum233.root Elkies28.K28Z019.datum234.root Elkies28.K28Z019.datum235.root
    66650 66651 66652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum233 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum233 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum233 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum234 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum234 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum234 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum235 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum235 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum235 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144753) =
      [(66650, 2), (66651, 2), (66652, 2)])

/-- Fully split scalar CSR row 144754, above 839087. -/
theorem row_144754 : ordinaryPi (FullData.A.row (144754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839087) := ⟨Elkies28.K28Z019.datum238.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144754 : Fin 149155) 839087
    Elkies28.K28Z019.datum238.translatedRoot Elkies28.K28Z019.datum239.translatedRoot Elkies28.K28Z019.datum240.translatedRoot
    Elkies28.K28Z019.datum238.exponent Elkies28.K28Z019.datum239.exponent Elkies28.K28Z019.datum240.exponent
    Elkies28.K28Z019.datum238.root Elkies28.K28Z019.datum239.root Elkies28.K28Z019.datum240.root
    66655 66656 66657
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum238 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum238 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum238 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum239 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum239 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum239 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum240 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum240 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum240 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66657, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144754) =
      [(66655, 2), (66656, 2), (66657, 2)])

/-- Fully split scalar CSR row 144755, above 839131. -/
theorem row_144755 : ordinaryPi (FullData.A.row (144755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839131) := ⟨Elkies28.K28Z019.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144755 : Fin 149155) 839131
    Elkies28.K28Z019.datum241.translatedRoot Elkies28.K28Z019.datum242.translatedRoot Elkies28.K28Z019.datum243.translatedRoot
    Elkies28.K28Z019.datum241.exponent Elkies28.K28Z019.datum242.exponent Elkies28.K28Z019.datum243.exponent
    Elkies28.K28Z019.datum241.root Elkies28.K28Z019.datum242.root Elkies28.K28Z019.datum243.root
    66658 66659 66660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum241 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum241 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum241 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum242 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum242 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum242 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum243 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum243 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum243 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144755) =
      [(66658, 2), (66659, 2), (66660, 2)])

/-- Fully split scalar CSR row 144756, above 839227. -/
theorem row_144756 : ordinaryPi (FullData.A.row (144756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839227) := ⟨Elkies28.K28Z019.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144756 : Fin 149155) 839227
    Elkies28.K28Z019.datum245.translatedRoot Elkies28.K28Z019.datum246.translatedRoot Elkies28.K28Z019.datum247.translatedRoot
    Elkies28.K28Z019.datum245.exponent Elkies28.K28Z019.datum246.exponent Elkies28.K28Z019.datum247.exponent
    Elkies28.K28Z019.datum245.root Elkies28.K28Z019.datum246.root Elkies28.K28Z019.datum247.root
    66662 66663 66664
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum245 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum245 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum245 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum246 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum246 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum246 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum247 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum247 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum247 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66664, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144756) =
      [(66662, 2), (66663, 2), (66664, 2)])

/-- Fully split scalar CSR row 144757, above 839269. -/
theorem row_144757 : ordinaryPi (FullData.A.row (144757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839269) := ⟨Elkies28.K28Z019.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144757 : Fin 149155) 839269
    Elkies28.K28Z019.datum249.translatedRoot Elkies28.K28Z019.datum250.translatedRoot Elkies28.K28Z019.datum251.translatedRoot
    Elkies28.K28Z019.datum249.exponent Elkies28.K28Z019.datum250.exponent Elkies28.K28Z019.datum251.exponent
    Elkies28.K28Z019.datum249.root Elkies28.K28Z019.datum250.root Elkies28.K28Z019.datum251.root
    66666 66667 66668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum249 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum249 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum249 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum250 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum250 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum250 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum251 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum251 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum251 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144757) =
      [(66666, 2), (66667, 2), (66668, 2)])

/-- Fully split scalar CSR row 144758, above 839381. -/
theorem row_144758 : ordinaryPi (FullData.A.row (144758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839381) := ⟨Elkies28.K28Z019.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144758 : Fin 149155) 839381
    Elkies28.K28Z019.datum255.translatedRoot Elkies28.K28Z019.datum256.translatedRoot Elkies28.K28Z019.datum257.translatedRoot
    Elkies28.K28Z019.datum255.exponent Elkies28.K28Z019.datum256.exponent Elkies28.K28Z019.datum257.exponent
    Elkies28.K28Z019.datum255.root Elkies28.K28Z019.datum256.root Elkies28.K28Z019.datum257.root
    66672 66673 66674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum255 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum255 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum255 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum256 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum256 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum256 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum257 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum257 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum257 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144758) =
      [(66672, 2), (66673, 2), (66674, 2)])

/-- Fully split scalar CSR row 144759, above 839413. -/
theorem row_144759 : ordinaryPi (FullData.A.row (144759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839413) := ⟨Elkies28.K28Z019.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144759 : Fin 149155) 839413
    Elkies28.K28Z019.datum258.translatedRoot Elkies28.K28Z019.datum259.translatedRoot Elkies28.K28Z019.datum260.translatedRoot
    Elkies28.K28Z019.datum258.exponent Elkies28.K28Z019.datum259.exponent Elkies28.K28Z019.datum260.exponent
    Elkies28.K28Z019.datum258.root Elkies28.K28Z019.datum259.root Elkies28.K28Z019.datum260.root
    66675 66676 66677
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum258 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum258 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum258 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum259 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum259 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum259 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum260 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum260 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum260 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66677, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144759) =
      [(66675, 2), (66676, 2), (66677, 2)])

/-- Fully split scalar CSR row 144760, above 839491. -/
theorem row_144760 : ordinaryPi (FullData.A.row (144760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839491) := ⟨Elkies28.K28Z019.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144760 : Fin 149155) 839491
    Elkies28.K28Z019.datum266.translatedRoot Elkies28.K28Z019.datum267.translatedRoot Elkies28.K28Z019.datum268.translatedRoot
    Elkies28.K28Z019.datum266.exponent Elkies28.K28Z019.datum267.exponent Elkies28.K28Z019.datum268.exponent
    Elkies28.K28Z019.datum266.root Elkies28.K28Z019.datum267.root Elkies28.K28Z019.datum268.root
    66683 66684 66685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum266 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum266 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum266 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum267 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum267 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum267 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum268 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum268 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum268 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144760) =
      [(66683, 2), (66684, 2), (66685, 2)])

/-- Fully split scalar CSR row 144761, above 839563. -/
theorem row_144761 : ordinaryPi (FullData.A.row (144761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839563) := ⟨Elkies28.K28Z019.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144761 : Fin 149155) 839563
    Elkies28.K28Z019.datum272.translatedRoot Elkies28.K28Z019.datum273.translatedRoot Elkies28.K28Z019.datum274.translatedRoot
    Elkies28.K28Z019.datum272.exponent Elkies28.K28Z019.datum273.exponent Elkies28.K28Z019.datum274.exponent
    Elkies28.K28Z019.datum272.root Elkies28.K28Z019.datum273.root Elkies28.K28Z019.datum274.root
    66689 66690 66691
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum272 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum272 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum272 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum273 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum273 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum273 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum274 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum274 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum274 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66691, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144761) =
      [(66689, 2), (66690, 2), (66691, 2)])

/-- Fully split scalar CSR row 144762, above 839603. -/
theorem row_144762 : ordinaryPi (FullData.A.row (144762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839603) := ⟨Elkies28.K28Z019.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144762 : Fin 149155) 839603
    Elkies28.K28Z019.datum276.translatedRoot Elkies28.K28Z019.datum277.translatedRoot Elkies28.K28Z019.datum278.translatedRoot
    Elkies28.K28Z019.datum276.exponent Elkies28.K28Z019.datum277.exponent Elkies28.K28Z019.datum278.exponent
    Elkies28.K28Z019.datum276.root Elkies28.K28Z019.datum277.root Elkies28.K28Z019.datum278.root
    66693 66694 66695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum276 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum276 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum276 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum277 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum277 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum277 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum278 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum278 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum278 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144762) =
      [(66693, 2), (66694, 2), (66695, 2)])

/-- Fully split scalar CSR row 144763, above 839617. -/
theorem row_144763 : ordinaryPi (FullData.A.row (144763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839617) := ⟨Elkies28.K28Z019.datum280.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144763 : Fin 149155) 839617
    Elkies28.K28Z019.datum280.translatedRoot Elkies28.K28Z019.datum281.translatedRoot Elkies28.K28Z019.datum282.translatedRoot
    Elkies28.K28Z019.datum280.exponent Elkies28.K28Z019.datum281.exponent Elkies28.K28Z019.datum282.exponent
    Elkies28.K28Z019.datum280.root Elkies28.K28Z019.datum281.root Elkies28.K28Z019.datum282.root
    66697 66698 66699
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum280 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum280 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum280 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum281 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum281 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum281 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum282 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum282 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum282 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66699, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144763) =
      [(66697, 2), (66698, 2), (66699, 2)])

/-- Fully split scalar CSR row 144764, above 839621. -/
theorem row_144764 : ordinaryPi (FullData.A.row (144764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839621) := ⟨Elkies28.K28Z019.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144764 : Fin 149155) 839621
    Elkies28.K28Z019.datum283.translatedRoot Elkies28.K28Z019.datum284.translatedRoot Elkies28.K28Z019.datum285.translatedRoot
    Elkies28.K28Z019.datum283.exponent Elkies28.K28Z019.datum284.exponent Elkies28.K28Z019.datum285.exponent
    Elkies28.K28Z019.datum283.root Elkies28.K28Z019.datum284.root Elkies28.K28Z019.datum285.root
    66700 66701 66702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum283 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum283 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum283 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum284 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum284 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum284 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum285 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum285 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum285 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144764) =
      [(66700, 2), (66701, 2), (66702, 2)])

/-- Fully split scalar CSR row 144765, above 839767. -/
theorem row_144765 : ordinaryPi (FullData.A.row (144765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839767) := ⟨Elkies28.K28Z019.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144765 : Fin 149155) 839767
    Elkies28.K28Z019.datum291.translatedRoot Elkies28.K28Z019.datum292.translatedRoot Elkies28.K28Z019.datum293.translatedRoot
    Elkies28.K28Z019.datum291.exponent Elkies28.K28Z019.datum292.exponent Elkies28.K28Z019.datum293.exponent
    Elkies28.K28Z019.datum291.root Elkies28.K28Z019.datum292.root Elkies28.K28Z019.datum293.root
    66708 66709 66710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum291 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum291 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum291 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum292 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum292 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum292 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum293 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum293 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum293 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144765) =
      [(66708, 2), (66709, 2), (66710, 2)])

/-- Fully split scalar CSR row 144766, above 839903. -/
theorem row_144766 : ordinaryPi (FullData.A.row (144766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839903) := ⟨Elkies28.K28Z019.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144766 : Fin 149155) 839903
    Elkies28.K28Z019.datum301.translatedRoot Elkies28.K28Z019.datum302.translatedRoot Elkies28.K28Z019.datum303.translatedRoot
    Elkies28.K28Z019.datum301.exponent Elkies28.K28Z019.datum302.exponent Elkies28.K28Z019.datum303.exponent
    Elkies28.K28Z019.datum301.root Elkies28.K28Z019.datum302.root Elkies28.K28Z019.datum303.root
    66718 66719 66720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum301 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum301 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum301 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum302 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum302 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum302 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum303 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum303 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum303 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144766) =
      [(66718, 2), (66719, 2), (66720, 2)])

/-- Fully split scalar CSR row 144767, above 839921. -/
theorem row_144767 : ordinaryPi (FullData.A.row (144767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 839921) := ⟨Elkies28.K28Z019.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144767 : Fin 149155) 839921
    Elkies28.K28Z019.datum304.translatedRoot Elkies28.K28Z019.datum305.translatedRoot Elkies28.K28Z019.datum306.translatedRoot
    Elkies28.K28Z019.datum304.exponent Elkies28.K28Z019.datum305.exponent Elkies28.K28Z019.datum306.exponent
    Elkies28.K28Z019.datum304.root Elkies28.K28Z019.datum305.root Elkies28.K28Z019.datum306.root
    66721 66722 66723
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum304 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum304 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum304 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum305 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum305 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum305 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum306 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum306 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum306 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66723, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144767) =
      [(66721, 2), (66722, 2), (66723, 2)])

/-- Fully split scalar CSR row 144768, above 840023. -/
theorem row_144768 : ordinaryPi (FullData.A.row (144768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 840023) := ⟨Elkies28.K28Z019.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144768 : Fin 149155) 840023
    Elkies28.K28Z019.datum309.translatedRoot Elkies28.K28Z019.datum310.translatedRoot Elkies28.K28Z019.datum311.translatedRoot
    Elkies28.K28Z019.datum309.exponent Elkies28.K28Z019.datum310.exponent Elkies28.K28Z019.datum311.exponent
    Elkies28.K28Z019.datum309.root Elkies28.K28Z019.datum310.root Elkies28.K28Z019.datum311.root
    66726 66727 66728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum309 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum309 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum309 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum310 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum310 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum310 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum311 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum311 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum311 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144768) =
      [(66726, 2), (66727, 2), (66728, 2)])

/-- Fully split scalar CSR row 144769, above 840053. -/
theorem row_144769 : ordinaryPi (FullData.A.row (144769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 840053) := ⟨Elkies28.K28Z019.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144769 : Fin 149155) 840053
    Elkies28.K28Z019.datum312.translatedRoot Elkies28.K28Z019.datum313.translatedRoot Elkies28.K28Z019.datum314.translatedRoot
    Elkies28.K28Z019.datum312.exponent Elkies28.K28Z019.datum313.exponent Elkies28.K28Z019.datum314.exponent
    Elkies28.K28Z019.datum312.root Elkies28.K28Z019.datum313.root Elkies28.K28Z019.datum314.root
    66729 66730 66731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum312 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum312 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum312 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum313 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum313 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum313 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum314 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum314 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum314 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144769) =
      [(66729, 2), (66730, 2), (66731, 2)])

/-- Fully split scalar CSR row 144770, above 840223. -/
theorem row_144770 : ordinaryPi (FullData.A.row (144770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 840223) := ⟨Elkies28.K28Z019.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144770 : Fin 149155) 840223
    Elkies28.K28Z019.datum321.translatedRoot Elkies28.K28Z019.datum322.translatedRoot Elkies28.K28Z019.datum323.translatedRoot
    Elkies28.K28Z019.datum321.exponent Elkies28.K28Z019.datum322.exponent Elkies28.K28Z019.datum323.exponent
    Elkies28.K28Z019.datum321.root Elkies28.K28Z019.datum322.root Elkies28.K28Z019.datum323.root
    66738 66739 66740
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum321 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum321 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum321 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum322 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum322 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum322 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum323 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum323 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum323 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66740, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144770) =
      [(66738, 2), (66739, 2), (66740, 2)])

/-- Fully split scalar CSR row 144771, above 840253. -/
theorem row_144771 : ordinaryPi (FullData.A.row (144771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 840253) := ⟨Elkies28.K28Z019.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144771 : Fin 149155) 840253
    Elkies28.K28Z019.datum325.translatedRoot Elkies28.K28Z019.datum326.translatedRoot Elkies28.K28Z019.datum327.translatedRoot
    Elkies28.K28Z019.datum325.exponent Elkies28.K28Z019.datum326.exponent Elkies28.K28Z019.datum327.exponent
    Elkies28.K28Z019.datum325.root Elkies28.K28Z019.datum326.root Elkies28.K28Z019.datum327.root
    66742 66743 66744
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum325 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum325 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum325 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum326 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum326 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum326 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum327 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum327 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum327 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66744, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144771) =
      [(66742, 2), (66743, 2), (66744, 2)])

/-- Fully split scalar CSR row 144772, above 840269. -/
theorem row_144772 : ordinaryPi (FullData.A.row (144772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 840269) := ⟨Elkies28.K28Z019.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144772 : Fin 149155) 840269
    Elkies28.K28Z019.datum328.translatedRoot Elkies28.K28Z019.datum329.translatedRoot Elkies28.K28Z019.datum330.translatedRoot
    Elkies28.K28Z019.datum328.exponent Elkies28.K28Z019.datum329.exponent Elkies28.K28Z019.datum330.exponent
    Elkies28.K28Z019.datum328.root Elkies28.K28Z019.datum329.root Elkies28.K28Z019.datum330.root
    66745 66746 66747
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum328 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum328 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum328 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum329 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum329 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum329 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum330 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum330 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum330 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66747, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144772) =
      [(66745, 2), (66746, 2), (66747, 2)])

/-- Fully split scalar CSR row 144773, above 840277. -/
theorem row_144773 : ordinaryPi (FullData.A.row (144773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 840277) := ⟨Elkies28.K28Z019.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144773 : Fin 149155) 840277
    Elkies28.K28Z019.datum331.translatedRoot Elkies28.K28Z019.datum332.translatedRoot Elkies28.K28Z019.datum333.translatedRoot
    Elkies28.K28Z019.datum331.exponent Elkies28.K28Z019.datum332.exponent Elkies28.K28Z019.datum333.exponent
    Elkies28.K28Z019.datum331.root Elkies28.K28Z019.datum332.root Elkies28.K28Z019.datum333.root
    66748 66749 66750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum331 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum331 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum331 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum332 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum332 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum332 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum333 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum333 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum333 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144773) =
      [(66748, 2), (66749, 2), (66750, 2)])

/-- Fully split scalar CSR row 144774, above 840451. -/
theorem row_144774 : ordinaryPi (FullData.A.row (144774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 840451) := ⟨Elkies28.K28Z019.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144774 : Fin 149155) 840451
    Elkies28.K28Z019.datum340.translatedRoot Elkies28.K28Z019.datum341.translatedRoot Elkies28.K28Z019.datum342.translatedRoot
    Elkies28.K28Z019.datum340.exponent Elkies28.K28Z019.datum341.exponent Elkies28.K28Z019.datum342.exponent
    Elkies28.K28Z019.datum340.root Elkies28.K28Z019.datum341.root Elkies28.K28Z019.datum342.root
    66757 66758 66759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum340 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum340 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum340 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum341 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum341 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum341 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum342 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum342 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum342 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144774) =
      [(66757, 2), (66758, 2), (66759, 2)])

/-- Fully split scalar CSR row 144775, above 840523. -/
theorem row_144775 : ordinaryPi (FullData.A.row (144775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 840523) := ⟨Elkies28.K28Z019.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144775 : Fin 149155) 840523
    Elkies28.K28Z019.datum347.translatedRoot Elkies28.K28Z019.datum348.translatedRoot Elkies28.K28Z019.datum349.translatedRoot
    Elkies28.K28Z019.datum347.exponent Elkies28.K28Z019.datum348.exponent Elkies28.K28Z019.datum349.exponent
    Elkies28.K28Z019.datum347.root Elkies28.K28Z019.datum348.root Elkies28.K28Z019.datum349.root
    66764 66765 66766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum347 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum347 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum347 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum348 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum348 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum348 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum349 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum349 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum349 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144775) =
      [(66764, 2), (66765, 2), (66766, 2)])

/-- Fully split scalar CSR row 144776, above 840571. -/
theorem row_144776 : ordinaryPi (FullData.A.row (144776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 840571) := ⟨Elkies28.K28Z019.datum351.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144776 : Fin 149155) 840571
    Elkies28.K28Z019.datum351.translatedRoot Elkies28.K28Z019.datum352.translatedRoot Elkies28.K28Z019.datum353.translatedRoot
    Elkies28.K28Z019.datum351.exponent Elkies28.K28Z019.datum352.exponent Elkies28.K28Z019.datum353.exponent
    Elkies28.K28Z019.datum351.root Elkies28.K28Z019.datum352.root Elkies28.K28Z019.datum353.root
    66768 66769 66770
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum351 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum351 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum351 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum352 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum352 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum352 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum353 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum353 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum353 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66770, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144776) =
      [(66768, 2), (66769, 2), (66770, 2)])

/-- Fully split scalar CSR row 144777, above 840661. -/
theorem row_144777 : ordinaryPi (FullData.A.row (144777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 840661) := ⟨Elkies28.K28Z019.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144777 : Fin 149155) 840661
    Elkies28.K28Z019.datum356.translatedRoot Elkies28.K28Z019.datum357.translatedRoot Elkies28.K28Z019.datum358.translatedRoot
    Elkies28.K28Z019.datum356.exponent Elkies28.K28Z019.datum357.exponent Elkies28.K28Z019.datum358.exponent
    Elkies28.K28Z019.datum356.root Elkies28.K28Z019.datum357.root Elkies28.K28Z019.datum358.root
    66773 66774 66775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum356 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum356 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum356 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum357 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum357 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum357 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum358 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum358 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum358 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144777) =
      [(66773, 2), (66774, 2), (66775, 2)])

/-- Fully split scalar CSR row 144778, above 840761. -/
theorem row_144778 : ordinaryPi (FullData.A.row (144778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 840761) := ⟨Elkies28.K28Z019.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144778 : Fin 149155) 840761
    Elkies28.K28Z019.datum363.translatedRoot Elkies28.K28Z019.datum364.translatedRoot Elkies28.K28Z019.datum365.translatedRoot
    Elkies28.K28Z019.datum363.exponent Elkies28.K28Z019.datum364.exponent Elkies28.K28Z019.datum365.exponent
    Elkies28.K28Z019.datum363.root Elkies28.K28Z019.datum364.root Elkies28.K28Z019.datum365.root
    66780 66781 66782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum363 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum363 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum363 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum364 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum364 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum364 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum365 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum365 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum365 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144778) =
      [(66780, 2), (66781, 2), (66782, 2)])

/-- Fully split scalar CSR row 144779, above 840907. -/
theorem row_144779 : ordinaryPi (FullData.A.row (144779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 840907) := ⟨Elkies28.K28Z019.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144779 : Fin 149155) 840907
    Elkies28.K28Z019.datum371.translatedRoot Elkies28.K28Z019.datum372.translatedRoot Elkies28.K28Z019.datum373.translatedRoot
    Elkies28.K28Z019.datum371.exponent Elkies28.K28Z019.datum372.exponent Elkies28.K28Z019.datum373.exponent
    Elkies28.K28Z019.datum371.root Elkies28.K28Z019.datum372.root Elkies28.K28Z019.datum373.root
    66788 66789 66790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum371 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum371 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum371 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum372 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum372 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum372 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum373 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum373 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum373 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144779) =
      [(66788, 2), (66789, 2), (66790, 2)])

/-- Fully split scalar CSR row 144780, above 840989. -/
theorem row_144780 : ordinaryPi (FullData.A.row (144780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 840989) := ⟨Elkies28.K28Z019.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144780 : Fin 149155) 840989
    Elkies28.K28Z019.datum379.translatedRoot Elkies28.K28Z019.datum380.translatedRoot Elkies28.K28Z019.datum381.translatedRoot
    Elkies28.K28Z019.datum379.exponent Elkies28.K28Z019.datum380.exponent Elkies28.K28Z019.datum381.exponent
    Elkies28.K28Z019.datum379.root Elkies28.K28Z019.datum380.root Elkies28.K28Z019.datum381.root
    66796 66797 66798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum379 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum379 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum379 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum380 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum380 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum380 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum381 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum381 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum381 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144780) =
      [(66796, 2), (66797, 2), (66798, 2)])

/-- Fully split scalar CSR row 144781, above 841081. -/
theorem row_144781 : ordinaryPi (FullData.A.row (144781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 841081) := ⟨Elkies28.K28Z019.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144781 : Fin 149155) 841081
    Elkies28.K28Z019.datum388.translatedRoot Elkies28.K28Z019.datum389.translatedRoot Elkies28.K28Z019.datum390.translatedRoot
    Elkies28.K28Z019.datum388.exponent Elkies28.K28Z019.datum389.exponent Elkies28.K28Z019.datum390.exponent
    Elkies28.K28Z019.datum388.root Elkies28.K28Z019.datum389.root Elkies28.K28Z019.datum390.root
    66805 66806 66807
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum388 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum388 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum388 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum389 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum389 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum389 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum390 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum390 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum390 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66807, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144781) =
      [(66805, 2), (66806, 2), (66807, 2)])

/-- Fully split scalar CSR row 144782, above 841147. -/
theorem row_144782 : ordinaryPi (FullData.A.row (144782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 841147) := ⟨Elkies28.K28Z019.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144782 : Fin 149155) 841147
    Elkies28.K28Z019.datum394.translatedRoot Elkies28.K28Z019.datum395.translatedRoot Elkies28.K28Z019.datum396.translatedRoot
    Elkies28.K28Z019.datum394.exponent Elkies28.K28Z019.datum395.exponent Elkies28.K28Z019.datum396.exponent
    Elkies28.K28Z019.datum394.root Elkies28.K28Z019.datum395.root Elkies28.K28Z019.datum396.root
    66811 66812 66813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum394 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum394 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum394 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum395 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum395 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum395 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum396 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum396 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum396 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144782) =
      [(66811, 2), (66812, 2), (66813, 2)])

/-- Fully split scalar CSR row 144783, above 841207. -/
theorem row_144783 : ordinaryPi (FullData.A.row (144783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 841207) := ⟨Elkies28.K28Z019.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144783 : Fin 149155) 841207
    Elkies28.K28Z019.datum398.translatedRoot Elkies28.K28Z019.datum399.translatedRoot Elkies28.K28Z019.datum400.translatedRoot
    Elkies28.K28Z019.datum398.exponent Elkies28.K28Z019.datum399.exponent Elkies28.K28Z019.datum400.exponent
    Elkies28.K28Z019.datum398.root Elkies28.K28Z019.datum399.root Elkies28.K28Z019.datum400.root
    66815 66816 66817
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum398 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum398 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum398 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum399 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum399 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum399 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum400 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum400 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum400 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66817, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144783) =
      [(66815, 2), (66816, 2), (66817, 2)])

/-- Fully split scalar CSR row 144784, above 841307. -/
theorem row_144784 : ordinaryPi (FullData.A.row (144784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 841307) := ⟨Elkies28.K28Z019.datum407.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144784 : Fin 149155) 841307
    Elkies28.K28Z019.datum407.translatedRoot Elkies28.K28Z019.datum408.translatedRoot Elkies28.K28Z019.datum409.translatedRoot
    Elkies28.K28Z019.datum407.exponent Elkies28.K28Z019.datum408.exponent Elkies28.K28Z019.datum409.exponent
    Elkies28.K28Z019.datum407.root Elkies28.K28Z019.datum408.root Elkies28.K28Z019.datum409.root
    66824 66825 66826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum407 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum407 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum407 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum408 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum408 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum408 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum409 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum409 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum409 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144784) =
      [(66824, 2), (66825, 2), (66826, 2)])

/-- Fully split scalar CSR row 144785, above 841327. -/
theorem row_144785 : ordinaryPi (FullData.A.row (144785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 841327) := ⟨Elkies28.K28Z019.datum410.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144785 : Fin 149155) 841327
    Elkies28.K28Z019.datum410.translatedRoot Elkies28.K28Z019.datum411.translatedRoot Elkies28.K28Z019.datum412.translatedRoot
    Elkies28.K28Z019.datum410.exponent Elkies28.K28Z019.datum411.exponent Elkies28.K28Z019.datum412.exponent
    Elkies28.K28Z019.datum410.root Elkies28.K28Z019.datum411.root Elkies28.K28Z019.datum412.root
    66827 66828 66829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum410 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum410 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum410 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum411 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum411 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum411 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum412 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum412 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum412 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144785) =
      [(66827, 2), (66828, 2), (66829, 2)])

/-- Fully split scalar CSR row 144786, above 841663. -/
theorem row_144786 : ordinaryPi (FullData.A.row (144786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 841663) := ⟨Elkies28.K28Z019.datum422.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144786 : Fin 149155) 841663
    Elkies28.K28Z019.datum422.translatedRoot Elkies28.K28Z019.datum423.translatedRoot Elkies28.K28Z019.datum424.translatedRoot
    Elkies28.K28Z019.datum422.exponent Elkies28.K28Z019.datum423.exponent Elkies28.K28Z019.datum424.exponent
    Elkies28.K28Z019.datum422.root Elkies28.K28Z019.datum423.root Elkies28.K28Z019.datum424.root
    66839 66840 66841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum422 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum422 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum422 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum423 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum423 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum423 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum424 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum424 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum424 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144786) =
      [(66839, 2), (66840, 2), (66841, 2)])

/-- Fully split scalar CSR row 144787, above 841727. -/
theorem row_144787 : ordinaryPi (FullData.A.row (144787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 841727) := ⟨Elkies28.K28Z019.datum427.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144787 : Fin 149155) 841727
    Elkies28.K28Z019.datum427.translatedRoot Elkies28.K28Z019.datum428.translatedRoot Elkies28.K28Z019.datum429.translatedRoot
    Elkies28.K28Z019.datum427.exponent Elkies28.K28Z019.datum428.exponent Elkies28.K28Z019.datum429.exponent
    Elkies28.K28Z019.datum427.root Elkies28.K28Z019.datum428.root Elkies28.K28Z019.datum429.root
    66844 66845 66846
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum427 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum427 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum427 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum428 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum428 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum428 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum429 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum429 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum429 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66846, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144787) =
      [(66844, 2), (66845, 2), (66846, 2)])

/-- Fully split scalar CSR row 144788, above 841751. -/
theorem row_144788 : ordinaryPi (FullData.A.row (144788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 841751) := ⟨Elkies28.K28Z019.datum431.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144788 : Fin 149155) 841751
    Elkies28.K28Z019.datum431.translatedRoot Elkies28.K28Z019.datum432.translatedRoot Elkies28.K28Z019.datum433.translatedRoot
    Elkies28.K28Z019.datum431.exponent Elkies28.K28Z019.datum432.exponent Elkies28.K28Z019.datum433.exponent
    Elkies28.K28Z019.datum431.root Elkies28.K28Z019.datum432.root Elkies28.K28Z019.datum433.root
    66848 66849 66850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum431 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum431 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum431 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum432 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum432 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum432 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum433 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum433 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum433 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144788) =
      [(66848, 2), (66849, 2), (66850, 2)])

/-- Fully split scalar CSR row 144789, above 841801. -/
theorem row_144789 : ordinaryPi (FullData.A.row (144789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 841801) := ⟨Elkies28.K28Z019.datum434.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144789 : Fin 149155) 841801
    Elkies28.K28Z019.datum434.translatedRoot Elkies28.K28Z019.datum435.translatedRoot Elkies28.K28Z019.datum436.translatedRoot
    Elkies28.K28Z019.datum434.exponent Elkies28.K28Z019.datum435.exponent Elkies28.K28Z019.datum436.exponent
    Elkies28.K28Z019.datum434.root Elkies28.K28Z019.datum435.root Elkies28.K28Z019.datum436.root
    66851 66852 66853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum434 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum434 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum434 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum435 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum435 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum435 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum436 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum436 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum436 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144789) =
      [(66851, 2), (66852, 2), (66853, 2)])

/-- Fully split scalar CSR row 144790, above 841873. -/
theorem row_144790 : ordinaryPi (FullData.A.row (144790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 841873) := ⟨Elkies28.K28Z019.datum439.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144790 : Fin 149155) 841873
    Elkies28.K28Z019.datum439.translatedRoot Elkies28.K28Z019.datum440.translatedRoot Elkies28.K28Z019.datum441.translatedRoot
    Elkies28.K28Z019.datum439.exponent Elkies28.K28Z019.datum440.exponent Elkies28.K28Z019.datum441.exponent
    Elkies28.K28Z019.datum439.root Elkies28.K28Z019.datum440.root Elkies28.K28Z019.datum441.root
    66856 66857 66858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum439 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum439 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum439 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum440 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum440 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum440 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum441 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum441 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum441 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144790) =
      [(66856, 2), (66857, 2), (66858, 2)])

/-- Fully split scalar CSR row 144791, above 841987. -/
theorem row_144791 : ordinaryPi (FullData.A.row (144791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 841987) := ⟨Elkies28.K28Z019.datum446.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144791 : Fin 149155) 841987
    Elkies28.K28Z019.datum446.translatedRoot Elkies28.K28Z019.datum447.translatedRoot Elkies28.K28Z019.datum448.translatedRoot
    Elkies28.K28Z019.datum446.exponent Elkies28.K28Z019.datum447.exponent Elkies28.K28Z019.datum448.exponent
    Elkies28.K28Z019.datum446.root Elkies28.K28Z019.datum447.root Elkies28.K28Z019.datum448.root
    66863 66864 66865
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum446 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum446 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum446 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum447 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum447 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum447 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum448 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum448 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum448 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66865, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144791) =
      [(66863, 2), (66864, 2), (66865, 2)])

/-- Fully split scalar CSR row 144792, above 842041. -/
theorem row_144792 : ordinaryPi (FullData.A.row (144792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842041) := ⟨Elkies28.K28Z019.datum450.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144792 : Fin 149155) 842041
    Elkies28.K28Z019.datum450.translatedRoot Elkies28.K28Z019.datum451.translatedRoot Elkies28.K28Z019.datum452.translatedRoot
    Elkies28.K28Z019.datum450.exponent Elkies28.K28Z019.datum451.exponent Elkies28.K28Z019.datum452.exponent
    Elkies28.K28Z019.datum450.root Elkies28.K28Z019.datum451.root Elkies28.K28Z019.datum452.root
    66867 66868 66869
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum450 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum450 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum450 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum451 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum451 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum451 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum452 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum452 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum452 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66869, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144792) =
      [(66867, 2), (66868, 2), (66869, 2)])

/-- Fully split scalar CSR row 144793, above 842081. -/
theorem row_144793 : ordinaryPi (FullData.A.row (144793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842081) := ⟨Elkies28.K28Z019.datum457.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144793 : Fin 149155) 842081
    Elkies28.K28Z019.datum457.translatedRoot Elkies28.K28Z019.datum458.translatedRoot Elkies28.K28Z019.datum459.translatedRoot
    Elkies28.K28Z019.datum457.exponent Elkies28.K28Z019.datum458.exponent Elkies28.K28Z019.datum459.exponent
    Elkies28.K28Z019.datum457.root Elkies28.K28Z019.datum458.root Elkies28.K28Z019.datum459.root
    66874 66875 66876
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum457 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum457 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum457 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum458 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum458 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum458 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum459 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum459 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum459 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66876, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144793) =
      [(66874, 2), (66875, 2), (66876, 2)])

/-- Fully split scalar CSR row 144794, above 842089. -/
theorem row_144794 : ordinaryPi (FullData.A.row (144794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842089) := ⟨Elkies28.K28Z019.datum461.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144794 : Fin 149155) 842089
    Elkies28.K28Z019.datum461.translatedRoot Elkies28.K28Z019.datum462.translatedRoot Elkies28.K28Z019.datum463.translatedRoot
    Elkies28.K28Z019.datum461.exponent Elkies28.K28Z019.datum462.exponent Elkies28.K28Z019.datum463.exponent
    Elkies28.K28Z019.datum461.root Elkies28.K28Z019.datum462.root Elkies28.K28Z019.datum463.root
    66878 66879 66880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum461 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum461 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum461 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum462 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum462 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum462 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum463 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum463 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum463 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144794) =
      [(66878, 2), (66879, 2), (66880, 2)])

/-- Fully split scalar CSR row 144795, above 842167. -/
theorem row_144795 : ordinaryPi (FullData.A.row (144795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842167) := ⟨Elkies28.K28Z019.datum469.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144795 : Fin 149155) 842167
    Elkies28.K28Z019.datum469.translatedRoot Elkies28.K28Z019.datum470.translatedRoot Elkies28.K28Z019.datum471.translatedRoot
    Elkies28.K28Z019.datum469.exponent Elkies28.K28Z019.datum470.exponent Elkies28.K28Z019.datum471.exponent
    Elkies28.K28Z019.datum469.root Elkies28.K28Z019.datum470.root Elkies28.K28Z019.datum471.root
    66886 66887 66888
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum469 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum469 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum469 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum470 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum470 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum470 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum471 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum471 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum471 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66888, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144795) =
      [(66886, 2), (66887, 2), (66888, 2)])

/-- Fully split scalar CSR row 144796, above 842209. -/
theorem row_144796 : ordinaryPi (FullData.A.row (144796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842209) := ⟨Elkies28.K28Z019.datum473.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144796 : Fin 149155) 842209
    Elkies28.K28Z019.datum473.translatedRoot Elkies28.K28Z019.datum474.translatedRoot Elkies28.K28Z019.datum475.translatedRoot
    Elkies28.K28Z019.datum473.exponent Elkies28.K28Z019.datum474.exponent Elkies28.K28Z019.datum475.exponent
    Elkies28.K28Z019.datum473.root Elkies28.K28Z019.datum474.root Elkies28.K28Z019.datum475.root
    66890 66891 66892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum473 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum473 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum473 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum474 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum474 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum474 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum475 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum475 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum475 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144796) =
      [(66890, 2), (66891, 2), (66892, 2)])

/-- Fully split scalar CSR row 144797, above 842249. -/
theorem row_144797 : ordinaryPi (FullData.A.row (144797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842249) := ⟨Elkies28.K28Z019.datum476.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144797 : Fin 149155) 842249
    Elkies28.K28Z019.datum476.translatedRoot Elkies28.K28Z019.datum477.translatedRoot Elkies28.K28Z019.datum478.translatedRoot
    Elkies28.K28Z019.datum476.exponent Elkies28.K28Z019.datum477.exponent Elkies28.K28Z019.datum478.exponent
    Elkies28.K28Z019.datum476.root Elkies28.K28Z019.datum477.root Elkies28.K28Z019.datum478.root
    66893 66894 66895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum476 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum476 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum476 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum477 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum477 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum477 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum478 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum478 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum478 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144797) =
      [(66893, 2), (66894, 2), (66895, 2)])

/-- Fully split scalar CSR row 144798, above 842267. -/
theorem row_144798 : ordinaryPi (FullData.A.row (144798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842267) := ⟨Elkies28.K28Z019.datum479.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144798 : Fin 149155) 842267
    Elkies28.K28Z019.datum479.translatedRoot Elkies28.K28Z019.datum480.translatedRoot Elkies28.K28Z019.datum481.translatedRoot
    Elkies28.K28Z019.datum479.exponent Elkies28.K28Z019.datum480.exponent Elkies28.K28Z019.datum481.exponent
    Elkies28.K28Z019.datum479.root Elkies28.K28Z019.datum480.root Elkies28.K28Z019.datum481.root
    66896 66897 66898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum479 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum479 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum479 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum480 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum480 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum480 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum481 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum481 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum481 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144798) =
      [(66896, 2), (66897, 2), (66898, 2)])

/-- Fully split scalar CSR row 144799, above 842339. -/
theorem row_144799 : ordinaryPi (FullData.A.row (144799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842339) := ⟨Elkies28.K28Z019.datum486.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144799 : Fin 149155) 842339
    Elkies28.K28Z019.datum486.translatedRoot Elkies28.K28Z019.datum487.translatedRoot Elkies28.K28Z019.datum488.translatedRoot
    Elkies28.K28Z019.datum486.exponent Elkies28.K28Z019.datum487.exponent Elkies28.K28Z019.datum488.exponent
    Elkies28.K28Z019.datum486.root Elkies28.K28Z019.datum487.root Elkies28.K28Z019.datum488.root
    66903 66904 66905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum486 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum486 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum486 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum487 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum487 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum487 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum488 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum488 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum488 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144799) =
      [(66903, 2), (66904, 2), (66905, 2)])

/-- Fully split scalar CSR row 144800, above 842371. -/
theorem row_144800 : ordinaryPi (FullData.A.row (144800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842371) := ⟨Elkies28.K28Z019.datum491.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144800 : Fin 149155) 842371
    Elkies28.K28Z019.datum491.translatedRoot Elkies28.K28Z019.datum492.translatedRoot Elkies28.K28Z019.datum493.translatedRoot
    Elkies28.K28Z019.datum491.exponent Elkies28.K28Z019.datum492.exponent Elkies28.K28Z019.datum493.exponent
    Elkies28.K28Z019.datum491.root Elkies28.K28Z019.datum492.root Elkies28.K28Z019.datum493.root
    66908 66909 66910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum491 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum491 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum491 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum492 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum492 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum492 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum493 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum493 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum493 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144800) =
      [(66908, 2), (66909, 2), (66910, 2)])

/-- Fully split scalar CSR row 144801, above 842393. -/
theorem row_144801 : ordinaryPi (FullData.A.row (144801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842393) := ⟨Elkies28.K28Z019.datum494.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144801 : Fin 149155) 842393
    Elkies28.K28Z019.datum494.translatedRoot Elkies28.K28Z019.datum495.translatedRoot Elkies28.K28Z019.datum496.translatedRoot
    Elkies28.K28Z019.datum494.exponent Elkies28.K28Z019.datum495.exponent Elkies28.K28Z019.datum496.exponent
    Elkies28.K28Z019.datum494.root Elkies28.K28Z019.datum495.root Elkies28.K28Z019.datum496.root
    66911 66912 66913
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum494 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum494 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum494 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum495 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum495 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum495 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum496 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum496 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum496 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66913, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144801) =
      [(66911, 2), (66912, 2), (66913, 2)])

/-- Fully split scalar CSR row 144802, above 842423. -/
theorem row_144802 : ordinaryPi (FullData.A.row (144802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842423) := ⟨Elkies28.K28Z019.datum499.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144802 : Fin 149155) 842423
    Elkies28.K28Z019.datum499.translatedRoot Elkies28.K28Z019.datum500.translatedRoot Elkies28.K28Z019.datum501.translatedRoot
    Elkies28.K28Z019.datum499.exponent Elkies28.K28Z019.datum500.exponent Elkies28.K28Z019.datum501.exponent
    Elkies28.K28Z019.datum499.root Elkies28.K28Z019.datum500.root Elkies28.K28Z019.datum501.root
    66916 66917 66918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum499 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum499 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum499 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum500 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum500 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum500 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum501 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum501 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum501 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144802) =
      [(66916, 2), (66917, 2), (66918, 2)])

/-- Fully split scalar CSR row 144803, above 842449. -/
theorem row_144803 : ordinaryPi (FullData.A.row (144803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842449) := ⟨Elkies28.K28Z019.datum503.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144803 : Fin 149155) 842449
    Elkies28.K28Z019.datum503.translatedRoot Elkies28.K28Z019.datum504.translatedRoot Elkies28.K28Z019.datum505.translatedRoot
    Elkies28.K28Z019.datum503.exponent Elkies28.K28Z019.datum504.exponent Elkies28.K28Z019.datum505.exponent
    Elkies28.K28Z019.datum503.root Elkies28.K28Z019.datum504.root Elkies28.K28Z019.datum505.root
    66920 66921 66922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum503 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum503 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum503 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum504 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum504 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum504 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum505 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum505 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum505 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144803) =
      [(66920, 2), (66921, 2), (66922, 2)])

/-- Fully split scalar CSR row 144804, above 842771. -/
theorem row_144804 : ordinaryPi (FullData.A.row (144804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842771) := ⟨Elkies28.K28Z019.datum520.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144804 : Fin 149155) 842771
    Elkies28.K28Z019.datum520.translatedRoot Elkies28.K28Z019.datum521.translatedRoot Elkies28.K28Z019.datum522.translatedRoot
    Elkies28.K28Z019.datum520.exponent Elkies28.K28Z019.datum521.exponent Elkies28.K28Z019.datum522.exponent
    Elkies28.K28Z019.datum520.root Elkies28.K28Z019.datum521.root Elkies28.K28Z019.datum522.root
    66937 66938 66939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum520 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum520 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum520 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum521 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum521 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum521 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum522 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum522 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum522 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144804) =
      [(66937, 2), (66938, 2), (66939, 2)])

/-- Fully split scalar CSR row 144805, above 842869. -/
theorem row_144805 : ordinaryPi (FullData.A.row (144805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842869) := ⟨Elkies28.K28Z019.datum527.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144805 : Fin 149155) 842869
    Elkies28.K28Z019.datum527.translatedRoot Elkies28.K28Z019.datum528.translatedRoot Elkies28.K28Z019.datum529.translatedRoot
    Elkies28.K28Z019.datum527.exponent Elkies28.K28Z019.datum528.exponent Elkies28.K28Z019.datum529.exponent
    Elkies28.K28Z019.datum527.root Elkies28.K28Z019.datum528.root Elkies28.K28Z019.datum529.root
    66944 66945 66946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum527 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum527 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum527 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum528 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum528 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum528 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum529 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum529 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum529 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144805) =
      [(66944, 2), (66945, 2), (66946, 2)])

/-- Fully split scalar CSR row 144806, above 842957. -/
theorem row_144806 : ordinaryPi (FullData.A.row (144806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842957) := ⟨Elkies28.K28Z019.datum533.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144806 : Fin 149155) 842957
    Elkies28.K28Z019.datum533.translatedRoot Elkies28.K28Z019.datum534.translatedRoot Elkies28.K28Z019.datum535.translatedRoot
    Elkies28.K28Z019.datum533.exponent Elkies28.K28Z019.datum534.exponent Elkies28.K28Z019.datum535.exponent
    Elkies28.K28Z019.datum533.root Elkies28.K28Z019.datum534.root Elkies28.K28Z019.datum535.root
    66950 66951 66952
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum533 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum533 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum533 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum534 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum534 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum534 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum535 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum535 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum535 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66952, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144806) =
      [(66950, 2), (66951, 2), (66952, 2)])

/-- Fully split scalar CSR row 144807, above 842977. -/
theorem row_144807 : ordinaryPi (FullData.A.row (144807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842977) := ⟨Elkies28.K28Z019.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144807 : Fin 149155) 842977
    Elkies28.K28Z019.datum537.translatedRoot Elkies28.K28Z019.datum538.translatedRoot Elkies28.K28Z019.datum539.translatedRoot
    Elkies28.K28Z019.datum537.exponent Elkies28.K28Z019.datum538.exponent Elkies28.K28Z019.datum539.exponent
    Elkies28.K28Z019.datum537.root Elkies28.K28Z019.datum538.root Elkies28.K28Z019.datum539.root
    66954 66955 66956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum537 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum537 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum537 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum538 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum538 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum538 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum539 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum539 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum539 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144807) =
      [(66954, 2), (66955, 2), (66956, 2)])

/-- Fully split scalar CSR row 144808, above 842987. -/
theorem row_144808 : ordinaryPi (FullData.A.row (144808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842987) := ⟨Elkies28.K28Z019.datum541.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144808 : Fin 149155) 842987
    Elkies28.K28Z019.datum541.translatedRoot Elkies28.K28Z019.datum542.translatedRoot Elkies28.K28Z019.datum543.translatedRoot
    Elkies28.K28Z019.datum541.exponent Elkies28.K28Z019.datum542.exponent Elkies28.K28Z019.datum543.exponent
    Elkies28.K28Z019.datum541.root Elkies28.K28Z019.datum542.root Elkies28.K28Z019.datum543.root
    66958 66959 66960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum541 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum541 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum541 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum542 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum542 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum542 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum543 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum543 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum543 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144808) =
      [(66958, 2), (66959, 2), (66960, 2)])

/-- Fully split scalar CSR row 144809, above 842993. -/
theorem row_144809 : ordinaryPi (FullData.A.row (144809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 842993) := ⟨Elkies28.K28Z019.datum544.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144809 : Fin 149155) 842993
    Elkies28.K28Z019.datum544.translatedRoot Elkies28.K28Z019.datum545.translatedRoot Elkies28.K28Z019.datum546.translatedRoot
    Elkies28.K28Z019.datum544.exponent Elkies28.K28Z019.datum545.exponent Elkies28.K28Z019.datum546.exponent
    Elkies28.K28Z019.datum544.root Elkies28.K28Z019.datum545.root Elkies28.K28Z019.datum546.root
    66961 66962 66963
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum544 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum544 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum544 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum545 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum545 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum545 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum546 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum546 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum546 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66963, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144809) =
      [(66961, 2), (66962, 2), (66963, 2)])

/-- Fully split scalar CSR row 144810, above 843131. -/
theorem row_144810 : ordinaryPi (FullData.A.row (144810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 843131) := ⟨Elkies28.K28Z019.datum550.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144810 : Fin 149155) 843131
    Elkies28.K28Z019.datum550.translatedRoot Elkies28.K28Z019.datum551.translatedRoot Elkies28.K28Z019.datum552.translatedRoot
    Elkies28.K28Z019.datum550.exponent Elkies28.K28Z019.datum551.exponent Elkies28.K28Z019.datum552.exponent
    Elkies28.K28Z019.datum550.root Elkies28.K28Z019.datum551.root Elkies28.K28Z019.datum552.root
    66967 66968 66969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum550 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum550 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum550 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum551 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum551 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum551 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum552 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum552 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum552 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144810) =
      [(66967, 2), (66968, 2), (66969, 2)])

/-- Fully split scalar CSR row 144811, above 843137. -/
theorem row_144811 : ordinaryPi (FullData.A.row (144811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 843137) := ⟨Elkies28.K28Z019.datum553.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144811 : Fin 149155) 843137
    Elkies28.K28Z019.datum553.translatedRoot Elkies28.K28Z019.datum554.translatedRoot Elkies28.K28Z019.datum555.translatedRoot
    Elkies28.K28Z019.datum553.exponent Elkies28.K28Z019.datum554.exponent Elkies28.K28Z019.datum555.exponent
    Elkies28.K28Z019.datum553.root Elkies28.K28Z019.datum554.root Elkies28.K28Z019.datum555.root
    66970 66971 66972
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum553 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum553 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum553 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum554 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum554 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum554 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum555 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum555 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum555 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66972, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144811) =
      [(66970, 2), (66971, 2), (66972, 2)])

/-- Fully split scalar CSR row 144812, above 843307. -/
theorem row_144812 : ordinaryPi (FullData.A.row (144812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 843307) := ⟨Elkies28.K28Z019.datum561.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144812 : Fin 149155) 843307
    Elkies28.K28Z019.datum561.translatedRoot Elkies28.K28Z019.datum562.translatedRoot Elkies28.K28Z019.datum563.translatedRoot
    Elkies28.K28Z019.datum561.exponent Elkies28.K28Z019.datum562.exponent Elkies28.K28Z019.datum563.exponent
    Elkies28.K28Z019.datum561.root Elkies28.K28Z019.datum562.root Elkies28.K28Z019.datum563.root
    66978 66979 66980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum561 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum561 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum561 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum562 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum562 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum562 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum563 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum563 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum563 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144812) =
      [(66978, 2), (66979, 2), (66980, 2)])

/-- Fully split scalar CSR row 144813, above 843371. -/
theorem row_144813 : ordinaryPi (FullData.A.row (144813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 843371) := ⟨Elkies28.K28Z019.datum566.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144813 : Fin 149155) 843371
    Elkies28.K28Z019.datum566.translatedRoot Elkies28.K28Z019.datum567.translatedRoot Elkies28.K28Z019.datum568.translatedRoot
    Elkies28.K28Z019.datum566.exponent Elkies28.K28Z019.datum567.exponent Elkies28.K28Z019.datum568.exponent
    Elkies28.K28Z019.datum566.root Elkies28.K28Z019.datum567.root Elkies28.K28Z019.datum568.root
    66983 66984 66985
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum566 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum566 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum566 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum567 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum567 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum567 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum568 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum568 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum568 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66985, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144813) =
      [(66983, 2), (66984, 2), (66985, 2)])

/-- Fully split scalar CSR row 144814, above 843503. -/
theorem row_144814 : ordinaryPi (FullData.A.row (144814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 843503) := ⟨Elkies28.K28Z019.datum576.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144814 : Fin 149155) 843503
    Elkies28.K28Z019.datum576.translatedRoot Elkies28.K28Z019.datum577.translatedRoot Elkies28.K28Z019.datum578.translatedRoot
    Elkies28.K28Z019.datum576.exponent Elkies28.K28Z019.datum577.exponent Elkies28.K28Z019.datum578.exponent
    Elkies28.K28Z019.datum576.root Elkies28.K28Z019.datum577.root Elkies28.K28Z019.datum578.root
    66993 66994 66995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum576 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum576 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum576 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum577 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum577 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum577 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum578 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum578 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum578 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144814) =
      [(66993, 2), (66994, 2), (66995, 2)])

/-- Fully split scalar CSR row 144815, above 843559. -/
theorem row_144815 : ordinaryPi (FullData.A.row (144815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 843559) := ⟨Elkies28.K28Z019.datum582.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144815 : Fin 149155) 843559
    Elkies28.K28Z019.datum582.translatedRoot Elkies28.K28Z019.datum583.translatedRoot Elkies28.K28Z019.datum584.translatedRoot
    Elkies28.K28Z019.datum582.exponent Elkies28.K28Z019.datum583.exponent Elkies28.K28Z019.datum584.exponent
    Elkies28.K28Z019.datum582.root Elkies28.K28Z019.datum583.root Elkies28.K28Z019.datum584.root
    66999 67000 67001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum582 ∈ Elkies28.K28C334.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum582 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum582 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum583 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum583 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum583 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum584 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum584 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum584 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144815) =
      [(66999, 2), (67000, 2), (67001, 2)])

/-- Fully split scalar CSR row 144816, above 843629. -/
theorem row_144816 : ordinaryPi (FullData.A.row (144816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 843629) := ⟨Elkies28.K28Z019.datum587.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144816 : Fin 149155) 843629
    Elkies28.K28Z019.datum587.translatedRoot Elkies28.K28Z019.datum588.translatedRoot Elkies28.K28Z019.datum589.translatedRoot
    Elkies28.K28Z019.datum587.exponent Elkies28.K28Z019.datum588.exponent Elkies28.K28Z019.datum589.exponent
    Elkies28.K28Z019.datum587.root Elkies28.K28Z019.datum588.root Elkies28.K28Z019.datum589.root
    67004 67005 67006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum587 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum587 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum587 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum588 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum588 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum588 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum589 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum589 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum589 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144816) =
      [(67004, 2), (67005, 2), (67006, 2)])

/-- Fully split scalar CSR row 144817, above 843757. -/
theorem row_144817 : ordinaryPi (FullData.A.row (144817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 843757) := ⟨Elkies28.K28Z019.datum592.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144817 : Fin 149155) 843757
    Elkies28.K28Z019.datum592.translatedRoot Elkies28.K28Z019.datum593.translatedRoot Elkies28.K28Z019.datum594.translatedRoot
    Elkies28.K28Z019.datum592.exponent Elkies28.K28Z019.datum593.exponent Elkies28.K28Z019.datum594.exponent
    Elkies28.K28Z019.datum592.root Elkies28.K28Z019.datum593.root Elkies28.K28Z019.datum594.root
    67009 67010 67011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum592 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum592 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum592 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum593 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum593 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum593 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum594 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum594 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum594 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144817) =
      [(67009, 2), (67010, 2), (67011, 2)])

/-- Fully split scalar CSR row 144818, above 843793. -/
theorem row_144818 : ordinaryPi (FullData.A.row (144818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 843793) := ⟨Elkies28.K28Z019.datum598.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144818 : Fin 149155) 843793
    Elkies28.K28Z019.datum598.translatedRoot Elkies28.K28Z019.datum599.translatedRoot Elkies28.K28Z019.datum600.translatedRoot
    Elkies28.K28Z019.datum598.exponent Elkies28.K28Z019.datum599.exponent Elkies28.K28Z019.datum600.exponent
    Elkies28.K28Z019.datum598.root Elkies28.K28Z019.datum599.root Elkies28.K28Z019.datum600.root
    67015 67016 67017
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum598 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum598 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum598 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum599 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum599 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum599 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum600 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum600 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum600 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67017, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144818) =
      [(67015, 2), (67016, 2), (67017, 2)])

/-- Fully split scalar CSR row 144819, above 843883. -/
theorem row_144819 : ordinaryPi (FullData.A.row (144819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 843883) := ⟨Elkies28.K28Z019.datum604.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144819 : Fin 149155) 843883
    Elkies28.K28Z019.datum604.translatedRoot Elkies28.K28Z019.datum605.translatedRoot Elkies28.K28Z019.datum606.translatedRoot
    Elkies28.K28Z019.datum604.exponent Elkies28.K28Z019.datum605.exponent Elkies28.K28Z019.datum606.exponent
    Elkies28.K28Z019.datum604.root Elkies28.K28Z019.datum605.root Elkies28.K28Z019.datum606.root
    67021 67022 67023
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum604 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum604 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum604 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum605 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum605 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum605 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum606 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum606 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum606 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67023, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144819) =
      [(67021, 2), (67022, 2), (67023, 2)])

/-- Fully split scalar CSR row 144820, above 843889. -/
theorem row_144820 : ordinaryPi (FullData.A.row (144820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 843889) := ⟨Elkies28.K28Z019.datum607.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144820 : Fin 149155) 843889
    Elkies28.K28Z019.datum607.translatedRoot Elkies28.K28Z019.datum608.translatedRoot Elkies28.K28Z019.datum609.translatedRoot
    Elkies28.K28Z019.datum607.exponent Elkies28.K28Z019.datum608.exponent Elkies28.K28Z019.datum609.exponent
    Elkies28.K28Z019.datum607.root Elkies28.K28Z019.datum608.root Elkies28.K28Z019.datum609.root
    67024 67025 67026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum607 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum607 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum607 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum608 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum608 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum608 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum609 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum609 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum609 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144820) =
      [(67024, 2), (67025, 2), (67026, 2)])

/-- Fully split scalar CSR row 144821, above 844043. -/
theorem row_144821 : ordinaryPi (FullData.A.row (144821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 844043) := ⟨Elkies28.K28Z019.datum613.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144821 : Fin 149155) 844043
    Elkies28.K28Z019.datum613.translatedRoot Elkies28.K28Z019.datum614.translatedRoot Elkies28.K28Z019.datum615.translatedRoot
    Elkies28.K28Z019.datum613.exponent Elkies28.K28Z019.datum614.exponent Elkies28.K28Z019.datum615.exponent
    Elkies28.K28Z019.datum613.root Elkies28.K28Z019.datum614.root Elkies28.K28Z019.datum615.root
    67030 67031 67032
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum613 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum613 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum613 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum613 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum613 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum614 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum614 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum614 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum615 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum615 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum615 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67032, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144821) =
      [(67030, 2), (67031, 2), (67032, 2)])

/-- Fully split scalar CSR row 144822, above 844117. -/
theorem row_144822 : ordinaryPi (FullData.A.row (144822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 844117) := ⟨Elkies28.K28Z019.datum620.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144822 : Fin 149155) 844117
    Elkies28.K28Z019.datum620.translatedRoot Elkies28.K28Z019.datum621.translatedRoot Elkies28.K28Z019.datum622.translatedRoot
    Elkies28.K28Z019.datum620.exponent Elkies28.K28Z019.datum621.exponent Elkies28.K28Z019.datum622.exponent
    Elkies28.K28Z019.datum620.root Elkies28.K28Z019.datum621.root Elkies28.K28Z019.datum622.root
    67037 67038 67039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum620 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum620 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum620 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum621 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum621 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum621 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum622 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum622 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum622 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144822) =
      [(67037, 2), (67038, 2), (67039, 2)])

/-- Fully split scalar CSR row 144823, above 844139. -/
theorem row_144823 : ordinaryPi (FullData.A.row (144823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 844139) := ⟨Elkies28.K28Z019.datum624.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144823 : Fin 149155) 844139
    Elkies28.K28Z019.datum624.translatedRoot Elkies28.K28Z019.datum625.translatedRoot Elkies28.K28Z019.datum626.translatedRoot
    Elkies28.K28Z019.datum624.exponent Elkies28.K28Z019.datum625.exponent Elkies28.K28Z019.datum626.exponent
    Elkies28.K28Z019.datum624.root Elkies28.K28Z019.datum625.root Elkies28.K28Z019.datum626.root
    67041 67042 67043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum624 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum624 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum624 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum625 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum625 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum625 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum626 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum626 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum626 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144823) =
      [(67041, 2), (67042, 2), (67043, 2)])

/-- Fully split scalar CSR row 144824, above 844157. -/
theorem row_144824 : ordinaryPi (FullData.A.row (144824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 844157) := ⟨Elkies28.K28Z019.datum628.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144824 : Fin 149155) 844157
    Elkies28.K28Z019.datum628.translatedRoot Elkies28.K28Z019.datum629.translatedRoot Elkies28.K28Z019.datum630.translatedRoot
    Elkies28.K28Z019.datum628.exponent Elkies28.K28Z019.datum629.exponent Elkies28.K28Z019.datum630.exponent
    Elkies28.K28Z019.datum628.root Elkies28.K28Z019.datum629.root Elkies28.K28Z019.datum630.root
    67045 67046 67047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum628 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum628 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum628 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum629 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum629 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum629 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum630 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum630 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum630 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144824) =
      [(67045, 2), (67046, 2), (67047, 2)])

/-- Fully split scalar CSR row 144825, above 844183. -/
theorem row_144825 : ordinaryPi (FullData.A.row (144825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 844183) := ⟨Elkies28.K28Z019.datum632.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144825 : Fin 149155) 844183
    Elkies28.K28Z019.datum632.translatedRoot Elkies28.K28Z019.datum633.translatedRoot Elkies28.K28Z019.datum634.translatedRoot
    Elkies28.K28Z019.datum632.exponent Elkies28.K28Z019.datum633.exponent Elkies28.K28Z019.datum634.exponent
    Elkies28.K28Z019.datum632.root Elkies28.K28Z019.datum633.root Elkies28.K28Z019.datum634.root
    67049 67050 67051
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum632 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum632 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum632 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum633 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum633 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum633 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum634 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum634 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum634 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67051, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144825) =
      [(67049, 2), (67050, 2), (67051, 2)])

/-- Fully split scalar CSR row 144826, above 844511. -/
theorem row_144826 : ordinaryPi (FullData.A.row (144826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 844511) := ⟨Elkies28.K28Z019.datum654.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144826 : Fin 149155) 844511
    Elkies28.K28Z019.datum654.translatedRoot Elkies28.K28Z019.datum655.translatedRoot Elkies28.K28Z019.datum656.translatedRoot
    Elkies28.K28Z019.datum654.exponent Elkies28.K28Z019.datum655.exponent Elkies28.K28Z019.datum656.exponent
    Elkies28.K28Z019.datum654.root Elkies28.K28Z019.datum655.root Elkies28.K28Z019.datum656.root
    67071 67072 67073
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum654 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum654 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum654 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum655 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum655 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum655 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum656 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum656 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum656 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67073, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144826) =
      [(67071, 2), (67072, 2), (67073, 2)])

/-- Fully split scalar CSR row 144827, above 844517. -/
theorem row_144827 : ordinaryPi (FullData.A.row (144827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 844517) := ⟨Elkies28.K28Z019.datum657.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144827 : Fin 149155) 844517
    Elkies28.K28Z019.datum657.translatedRoot Elkies28.K28Z019.datum658.translatedRoot Elkies28.K28Z019.datum659.translatedRoot
    Elkies28.K28Z019.datum657.exponent Elkies28.K28Z019.datum658.exponent Elkies28.K28Z019.datum659.exponent
    Elkies28.K28Z019.datum657.root Elkies28.K28Z019.datum658.root Elkies28.K28Z019.datum659.root
    67074 67075 67076
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum657 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum657 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum657 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum658 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum658 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum658 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum659 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum659 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum659 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67076, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144827) =
      [(67074, 2), (67075, 2), (67076, 2)])

/-- Fully split scalar CSR row 144828, above 844609. -/
theorem row_144828 : ordinaryPi (FullData.A.row (144828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 844609) := ⟨Elkies28.K28Z019.datum664.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144828 : Fin 149155) 844609
    Elkies28.K28Z019.datum664.translatedRoot Elkies28.K28Z019.datum665.translatedRoot Elkies28.K28Z019.datum666.translatedRoot
    Elkies28.K28Z019.datum664.exponent Elkies28.K28Z019.datum665.exponent Elkies28.K28Z019.datum666.exponent
    Elkies28.K28Z019.datum664.root Elkies28.K28Z019.datum665.root Elkies28.K28Z019.datum666.root
    67081 67082 67083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum664 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum664 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum664 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum665 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum665 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum665 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum666 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum666 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum666 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144828) =
      [(67081, 2), (67082, 2), (67083, 2)])

/-- Fully split scalar CSR row 144829, above 844897. -/
theorem row_144829 : ordinaryPi (FullData.A.row (144829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 844897) := ⟨Elkies28.K28Z019.datum678.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144829 : Fin 149155) 844897
    Elkies28.K28Z019.datum678.translatedRoot Elkies28.K28Z019.datum679.translatedRoot Elkies28.K28Z019.datum680.translatedRoot
    Elkies28.K28Z019.datum678.exponent Elkies28.K28Z019.datum679.exponent Elkies28.K28Z019.datum680.exponent
    Elkies28.K28Z019.datum678.root Elkies28.K28Z019.datum679.root Elkies28.K28Z019.datum680.root
    67095 67096 67097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum678 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum678 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum678 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum679 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum679 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum679 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum680 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum680 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum680 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144829) =
      [(67095, 2), (67096, 2), (67097, 2)])

/-- Fully split scalar CSR row 144830, above 845099. -/
theorem row_144830 : ordinaryPi (FullData.A.row (144830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845099) := ⟨Elkies28.K28Z019.datum689.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144830 : Fin 149155) 845099
    Elkies28.K28Z019.datum689.translatedRoot Elkies28.K28Z019.datum690.translatedRoot Elkies28.K28Z019.datum691.translatedRoot
    Elkies28.K28Z019.datum689.exponent Elkies28.K28Z019.datum690.exponent Elkies28.K28Z019.datum691.exponent
    Elkies28.K28Z019.datum689.root Elkies28.K28Z019.datum690.root Elkies28.K28Z019.datum691.root
    67106 67107 67108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum689 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum689 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum689 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum690 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum690 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum690 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum691 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum691 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum691 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144830) =
      [(67106, 2), (67107, 2), (67108, 2)])

/-- Fully split scalar CSR row 144831, above 845111. -/
theorem row_144831 : ordinaryPi (FullData.A.row (144831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845111) := ⟨Elkies28.K28Z019.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144831 : Fin 149155) 845111
    Elkies28.K28Z019.datum692.translatedRoot Elkies28.K28Z019.datum693.translatedRoot Elkies28.K28Z019.datum694.translatedRoot
    Elkies28.K28Z019.datum692.exponent Elkies28.K28Z019.datum693.exponent Elkies28.K28Z019.datum694.exponent
    Elkies28.K28Z019.datum692.root Elkies28.K28Z019.datum693.root Elkies28.K28Z019.datum694.root
    67109 67110 67111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum692 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum692 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum692 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum693 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum693 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum693 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum694 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum694 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum694 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144831) =
      [(67109, 2), (67110, 2), (67111, 2)])

/-- Fully split scalar CSR row 144832, above 845179. -/
theorem row_144832 : ordinaryPi (FullData.A.row (144832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845179) := ⟨Elkies28.K28Z019.datum698.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144832 : Fin 149155) 845179
    Elkies28.K28Z019.datum698.translatedRoot Elkies28.K28Z019.datum699.translatedRoot Elkies28.K28Z019.datum700.translatedRoot
    Elkies28.K28Z019.datum698.exponent Elkies28.K28Z019.datum699.exponent Elkies28.K28Z019.datum700.exponent
    Elkies28.K28Z019.datum698.root Elkies28.K28Z019.datum699.root Elkies28.K28Z019.datum700.root
    67115 67116 67117
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum698 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum698 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum698 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum699 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum699 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum699 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum700 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum700 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum700 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67117, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144832) =
      [(67115, 2), (67116, 2), (67117, 2)])

/-- Fully split scalar CSR row 144833, above 845183. -/
theorem row_144833 : ordinaryPi (FullData.A.row (144833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845183) := ⟨Elkies28.K28Z019.datum701.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144833 : Fin 149155) 845183
    Elkies28.K28Z019.datum701.translatedRoot Elkies28.K28Z019.datum702.translatedRoot Elkies28.K28Z019.datum703.translatedRoot
    Elkies28.K28Z019.datum701.exponent Elkies28.K28Z019.datum702.exponent Elkies28.K28Z019.datum703.exponent
    Elkies28.K28Z019.datum701.root Elkies28.K28Z019.datum702.root Elkies28.K28Z019.datum703.root
    67118 67119 67120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum701 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum701 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum701 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum702 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum702 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum702 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum703 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum703 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum703 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144833) =
      [(67118, 2), (67119, 2), (67120, 2)])

/-- Fully split scalar CSR row 144834, above 845231. -/
theorem row_144834 : ordinaryPi (FullData.A.row (144834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845231) := ⟨Elkies28.K28Z019.datum707.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144834 : Fin 149155) 845231
    Elkies28.K28Z019.datum707.translatedRoot Elkies28.K28Z019.datum708.translatedRoot Elkies28.K28Z019.datum709.translatedRoot
    Elkies28.K28Z019.datum707.exponent Elkies28.K28Z019.datum708.exponent Elkies28.K28Z019.datum709.exponent
    Elkies28.K28Z019.datum707.root Elkies28.K28Z019.datum708.root Elkies28.K28Z019.datum709.root
    67124 67125 67126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum707 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum707 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum707 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum708 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum708 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum708 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum709 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum709 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum709 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144834) =
      [(67124, 2), (67125, 2), (67126, 2)])

/-- Fully split scalar CSR row 144835, above 845303. -/
theorem row_144835 : ordinaryPi (FullData.A.row (144835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845303) := ⟨Elkies28.K28Z019.datum710.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144835 : Fin 149155) 845303
    Elkies28.K28Z019.datum710.translatedRoot Elkies28.K28Z019.datum711.translatedRoot Elkies28.K28Z019.datum712.translatedRoot
    Elkies28.K28Z019.datum710.exponent Elkies28.K28Z019.datum711.exponent Elkies28.K28Z019.datum712.exponent
    Elkies28.K28Z019.datum710.root Elkies28.K28Z019.datum711.root Elkies28.K28Z019.datum712.root
    67127 67128 67129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum710 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum710 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum710 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum711 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum711 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum711 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum712 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum712 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum712 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144835) =
      [(67127, 2), (67128, 2), (67129, 2)])

/-- Fully split scalar CSR row 144836, above 845357. -/
theorem row_144836 : ordinaryPi (FullData.A.row (144836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845357) := ⟨Elkies28.K28Z019.datum714.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144836 : Fin 149155) 845357
    Elkies28.K28Z019.datum714.translatedRoot Elkies28.K28Z019.datum715.translatedRoot Elkies28.K28Z019.datum716.translatedRoot
    Elkies28.K28Z019.datum714.exponent Elkies28.K28Z019.datum715.exponent Elkies28.K28Z019.datum716.exponent
    Elkies28.K28Z019.datum714.root Elkies28.K28Z019.datum715.root Elkies28.K28Z019.datum716.root
    67131 67132 67133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum714 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum714 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum714 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum715 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum715 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum715 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum716 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum716 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum716 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144836) =
      [(67131, 2), (67132, 2), (67133, 2)])

/-- Fully split scalar CSR row 144837, above 845363. -/
theorem row_144837 : ordinaryPi (FullData.A.row (144837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845363) := ⟨Elkies28.K28Z019.datum717.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144837 : Fin 149155) 845363
    Elkies28.K28Z019.datum717.translatedRoot Elkies28.K28Z019.datum718.translatedRoot Elkies28.K28Z019.datum719.translatedRoot
    Elkies28.K28Z019.datum717.exponent Elkies28.K28Z019.datum718.exponent Elkies28.K28Z019.datum719.exponent
    Elkies28.K28Z019.datum717.root Elkies28.K28Z019.datum718.root Elkies28.K28Z019.datum719.root
    67134 67135 67136
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum717 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum717 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum717 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum718 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum718 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum718 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum719 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum719 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum719 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67136, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144837) =
      [(67134, 2), (67135, 2), (67136, 2)])

/-- Fully split scalar CSR row 144838, above 845431. -/
theorem row_144838 : ordinaryPi (FullData.A.row (144838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845431) := ⟨Elkies28.K28Z019.datum721.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144838 : Fin 149155) 845431
    Elkies28.K28Z019.datum721.translatedRoot Elkies28.K28Z019.datum722.translatedRoot Elkies28.K28Z019.datum723.translatedRoot
    Elkies28.K28Z019.datum721.exponent Elkies28.K28Z019.datum722.exponent Elkies28.K28Z019.datum723.exponent
    Elkies28.K28Z019.datum721.root Elkies28.K28Z019.datum722.root Elkies28.K28Z019.datum723.root
    67138 67139 67140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum721 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum721 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum721 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum722 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum722 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum722 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum723 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum723 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum723 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144838) =
      [(67138, 2), (67139, 2), (67140, 2)])

/-- Fully split scalar CSR row 144839, above 845653. -/
theorem row_144839 : ordinaryPi (FullData.A.row (144839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845653) := ⟨Elkies28.K28Z019.datum732.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144839 : Fin 149155) 845653
    Elkies28.K28Z019.datum732.translatedRoot Elkies28.K28Z019.datum733.translatedRoot Elkies28.K28Z019.datum734.translatedRoot
    Elkies28.K28Z019.datum732.exponent Elkies28.K28Z019.datum733.exponent Elkies28.K28Z019.datum734.exponent
    Elkies28.K28Z019.datum732.root Elkies28.K28Z019.datum733.root Elkies28.K28Z019.datum734.root
    67149 67150 67151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum732 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum732 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum732 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum733 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum733 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum733 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum734 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum734 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum734 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144839) =
      [(67149, 2), (67150, 2), (67151, 2)])

/-- Fully split scalar CSR row 144840, above 845771. -/
theorem row_144840 : ordinaryPi (FullData.A.row (144840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845771) := ⟨Elkies28.K28Z019.datum738.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144840 : Fin 149155) 845771
    Elkies28.K28Z019.datum738.translatedRoot Elkies28.K28Z019.datum739.translatedRoot Elkies28.K28Z019.datum740.translatedRoot
    Elkies28.K28Z019.datum738.exponent Elkies28.K28Z019.datum739.exponent Elkies28.K28Z019.datum740.exponent
    Elkies28.K28Z019.datum738.root Elkies28.K28Z019.datum739.root Elkies28.K28Z019.datum740.root
    67155 67156 67157
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum738 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum738 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum738 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum739 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum739 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum739 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum739 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum739 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum740 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum740 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum740 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67157, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144840) =
      [(67155, 2), (67156, 2), (67157, 2)])

/-- Fully split scalar CSR row 144841, above 845777. -/
theorem row_144841 : ordinaryPi (FullData.A.row (144841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845777) := ⟨Elkies28.K28Z019.datum741.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144841 : Fin 149155) 845777
    Elkies28.K28Z019.datum741.translatedRoot Elkies28.K28Z019.datum742.translatedRoot Elkies28.K28Z019.datum743.translatedRoot
    Elkies28.K28Z019.datum741.exponent Elkies28.K28Z019.datum742.exponent Elkies28.K28Z019.datum743.exponent
    Elkies28.K28Z019.datum741.root Elkies28.K28Z019.datum742.root Elkies28.K28Z019.datum743.root
    67158 67159 67160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum741 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum741 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum741 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum742 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum742 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum742 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum743 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum743 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum743 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144841) =
      [(67158, 2), (67159, 2), (67160, 2)])

/-- Fully split scalar CSR row 144842, above 845809. -/
theorem row_144842 : ordinaryPi (FullData.A.row (144842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845809) := ⟨Elkies28.K28Z019.datum744.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144842 : Fin 149155) 845809
    Elkies28.K28Z019.datum744.translatedRoot Elkies28.K28Z019.datum745.translatedRoot Elkies28.K28Z019.datum746.translatedRoot
    Elkies28.K28Z019.datum744.exponent Elkies28.K28Z019.datum745.exponent Elkies28.K28Z019.datum746.exponent
    Elkies28.K28Z019.datum744.root Elkies28.K28Z019.datum745.root Elkies28.K28Z019.datum746.root
    67161 67162 67163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum744 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum744 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum744 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum745 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum745 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum745 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum746 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum746 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum746 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144842) =
      [(67161, 2), (67162, 2), (67163, 2)])

/-- Fully split scalar CSR row 144843, above 845863. -/
theorem row_144843 : ordinaryPi (FullData.A.row (144843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845863) := ⟨Elkies28.K28Z019.datum748.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144843 : Fin 149155) 845863
    Elkies28.K28Z019.datum748.translatedRoot Elkies28.K28Z019.datum749.translatedRoot Elkies28.K28Z019.datum750.translatedRoot
    Elkies28.K28Z019.datum748.exponent Elkies28.K28Z019.datum749.exponent Elkies28.K28Z019.datum750.exponent
    Elkies28.K28Z019.datum748.root Elkies28.K28Z019.datum749.root Elkies28.K28Z019.datum750.root
    67165 67166 67167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum748 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum748 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum748 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum749 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum749 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum749 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum750 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum750 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum750 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144843) =
      [(67165, 2), (67166, 2), (67167, 2)])

/-- Fully split scalar CSR row 144844, above 845927. -/
theorem row_144844 : ordinaryPi (FullData.A.row (144844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845927) := ⟨Elkies28.K28Z019.datum754.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144844 : Fin 149155) 845927
    Elkies28.K28Z019.datum754.translatedRoot Elkies28.K28Z019.datum755.translatedRoot Elkies28.K28Z019.datum756.translatedRoot
    Elkies28.K28Z019.datum754.exponent Elkies28.K28Z019.datum755.exponent Elkies28.K28Z019.datum756.exponent
    Elkies28.K28Z019.datum754.root Elkies28.K28Z019.datum755.root Elkies28.K28Z019.datum756.root
    67171 67172 67173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum754 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum754 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum754 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum755 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum755 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum755 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum756 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum756 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum756 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144844) =
      [(67171, 2), (67172, 2), (67173, 2)])

/-- Fully split scalar CSR row 144845, above 845951. -/
theorem row_144845 : ordinaryPi (FullData.A.row (144845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 845951) := ⟨Elkies28.K28Z019.datum758.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144845 : Fin 149155) 845951
    Elkies28.K28Z019.datum758.translatedRoot Elkies28.K28Z019.datum759.translatedRoot Elkies28.K28Z019.datum760.translatedRoot
    Elkies28.K28Z019.datum758.exponent Elkies28.K28Z019.datum759.exponent Elkies28.K28Z019.datum760.exponent
    Elkies28.K28Z019.datum758.root Elkies28.K28Z019.datum759.root Elkies28.K28Z019.datum760.root
    67175 67176 67177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum758 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum758 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum758 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum759 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum759 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum759 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum760 ∈ Elkies28.K28C335.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum760 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum760 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨67177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144845) =
      [(67175, 2), (67176, 2), (67177, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
