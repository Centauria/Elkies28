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
/-- Fully split scalar CSR row 138646, above 350729. -/
theorem row_138646 : ordinaryPi (FullData.A.row (138646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 350729) := ⟨Elkies28.K28Q031.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138646 : Fin 149155) 350729
    Elkies28.K28Q031.datum179.translatedRoot Elkies28.K28Q031.datum180.translatedRoot Elkies28.K28Q031.datum181.translatedRoot
    Elkies28.K28Q031.datum179.exponent Elkies28.K28Q031.datum180.exponent Elkies28.K28Q031.datum181.exponent
    Elkies28.K28Q031.datum179.root Elkies28.K28Q031.datum180.root Elkies28.K28Q031.datum181.root
    29996 29997 29998
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum179 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum179 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum180 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum180 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum181 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum181 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29998, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138646) =
      [(29996, 2), (29997, 2), (29998, 2)])

/-- Fully split scalar CSR row 138647, above 350731. -/
theorem row_138647 : ordinaryPi (FullData.A.row (138647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 350731) := ⟨Elkies28.K28Q031.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138647 : Fin 149155) 350731
    Elkies28.K28Q031.datum182.translatedRoot Elkies28.K28Q031.datum183.translatedRoot Elkies28.K28Q031.datum184.translatedRoot
    Elkies28.K28Q031.datum182.exponent Elkies28.K28Q031.datum183.exponent Elkies28.K28Q031.datum184.exponent
    Elkies28.K28Q031.datum182.root Elkies28.K28Q031.datum183.root Elkies28.K28Q031.datum184.root
    29999 30000 30001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum182 ∈ Elkies28.K28C149.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum182 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨29999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum183 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum183 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum184 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum184 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum184 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138647) =
      [(29999, 2), (30000, 2), (30001, 2)])

/-- Fully split scalar CSR row 138648, above 350971. -/
theorem row_138648 : ordinaryPi (FullData.A.row (138648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 350971) := ⟨Elkies28.K28Q031.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138648 : Fin 149155) 350971
    Elkies28.K28Q031.datum194.translatedRoot Elkies28.K28Q031.datum195.translatedRoot Elkies28.K28Q031.datum196.translatedRoot
    Elkies28.K28Q031.datum194.exponent Elkies28.K28Q031.datum195.exponent Elkies28.K28Q031.datum196.exponent
    Elkies28.K28Q031.datum194.root Elkies28.K28Q031.datum195.root Elkies28.K28Q031.datum196.root
    30011 30012 30013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum194 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum194 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum195 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum195 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum196 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum196 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum196 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138648) =
      [(30011, 2), (30012, 2), (30013, 2)])

/-- Fully split scalar CSR row 138649, above 351031. -/
theorem row_138649 : ordinaryPi (FullData.A.row (138649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351031) := ⟨Elkies28.K28Q031.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138649 : Fin 149155) 351031
    Elkies28.K28Q031.datum201.translatedRoot Elkies28.K28Q031.datum202.translatedRoot Elkies28.K28Q031.datum203.translatedRoot
    Elkies28.K28Q031.datum201.exponent Elkies28.K28Q031.datum202.exponent Elkies28.K28Q031.datum203.exponent
    Elkies28.K28Q031.datum201.root Elkies28.K28Q031.datum202.root Elkies28.K28Q031.datum203.root
    30018 30019 30020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum201 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum201 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum202 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum202 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum203 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum203 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138649) =
      [(30018, 2), (30019, 2), (30020, 2)])

/-- Fully split scalar CSR row 138650, above 351061. -/
theorem row_138650 : ordinaryPi (FullData.A.row (138650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351061) := ⟨Elkies28.K28Q031.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138650 : Fin 149155) 351061
    Elkies28.K28Q031.datum209.translatedRoot Elkies28.K28Q031.datum210.translatedRoot Elkies28.K28Q031.datum211.translatedRoot
    Elkies28.K28Q031.datum209.exponent Elkies28.K28Q031.datum210.exponent Elkies28.K28Q031.datum211.exponent
    Elkies28.K28Q031.datum209.root Elkies28.K28Q031.datum210.root Elkies28.K28Q031.datum211.root
    30026 30027 30028
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum209 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum209 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum209 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum210 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum210 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum211 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum211 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30028, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138650) =
      [(30026, 2), (30027, 2), (30028, 2)])

/-- Fully split scalar CSR row 138651, above 351121. -/
theorem row_138651 : ordinaryPi (FullData.A.row (138651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351121) := ⟨Elkies28.K28Q031.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138651 : Fin 149155) 351121
    Elkies28.K28Q031.datum212.translatedRoot Elkies28.K28Q031.datum213.translatedRoot Elkies28.K28Q031.datum214.translatedRoot
    Elkies28.K28Q031.datum212.exponent Elkies28.K28Q031.datum213.exponent Elkies28.K28Q031.datum214.exponent
    Elkies28.K28Q031.datum212.root Elkies28.K28Q031.datum213.root Elkies28.K28Q031.datum214.root
    30029 30030 30031
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum212 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum212 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum213 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum213 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum214 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum214 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30031, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138651) =
      [(30029, 2), (30030, 2), (30031, 2)])

/-- Fully split scalar CSR row 138652, above 351157. -/
theorem row_138652 : ordinaryPi (FullData.A.row (138652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351157) := ⟨Elkies28.K28Q031.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138652 : Fin 149155) 351157
    Elkies28.K28Q031.datum215.translatedRoot Elkies28.K28Q031.datum216.translatedRoot Elkies28.K28Q031.datum217.translatedRoot
    Elkies28.K28Q031.datum215.exponent Elkies28.K28Q031.datum216.exponent Elkies28.K28Q031.datum217.exponent
    Elkies28.K28Q031.datum215.root Elkies28.K28Q031.datum216.root Elkies28.K28Q031.datum217.root
    30032 30033 30034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum215 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum215 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum216 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum216 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum217 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum217 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138652) =
      [(30032, 2), (30033, 2), (30034, 2)])

/-- Fully split scalar CSR row 138653, above 351223. -/
theorem row_138653 : ordinaryPi (FullData.A.row (138653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351223) := ⟨Elkies28.K28Q031.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138653 : Fin 149155) 351223
    Elkies28.K28Q031.datum218.translatedRoot Elkies28.K28Q031.datum219.translatedRoot Elkies28.K28Q031.datum220.translatedRoot
    Elkies28.K28Q031.datum218.exponent Elkies28.K28Q031.datum219.exponent Elkies28.K28Q031.datum220.exponent
    Elkies28.K28Q031.datum218.root Elkies28.K28Q031.datum219.root Elkies28.K28Q031.datum220.root
    30035 30036 30037
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum218 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum218 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum219 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum219 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum220 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum220 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30037, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138653) =
      [(30035, 2), (30036, 2), (30037, 2)])

/-- Fully split scalar CSR row 138654, above 351289. -/
theorem row_138654 : ordinaryPi (FullData.A.row (138654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351289) := ⟨Elkies28.K28Q031.datum225.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138654 : Fin 149155) 351289
    Elkies28.K28Q031.datum225.translatedRoot Elkies28.K28Q031.datum226.translatedRoot Elkies28.K28Q031.datum227.translatedRoot
    Elkies28.K28Q031.datum225.exponent Elkies28.K28Q031.datum226.exponent Elkies28.K28Q031.datum227.exponent
    Elkies28.K28Q031.datum225.root Elkies28.K28Q031.datum226.root Elkies28.K28Q031.datum227.root
    30042 30043 30044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum225 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum225 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum226 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum226 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum227 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum227 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138654) =
      [(30042, 2), (30043, 2), (30044, 2)])

/-- Fully split scalar CSR row 138655, above 351293. -/
theorem row_138655 : ordinaryPi (FullData.A.row (138655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351293) := ⟨Elkies28.K28Q031.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138655 : Fin 149155) 351293
    Elkies28.K28Q031.datum228.translatedRoot Elkies28.K28Q031.datum229.translatedRoot Elkies28.K28Q031.datum230.translatedRoot
    Elkies28.K28Q031.datum228.exponent Elkies28.K28Q031.datum229.exponent Elkies28.K28Q031.datum230.exponent
    Elkies28.K28Q031.datum228.root Elkies28.K28Q031.datum229.root Elkies28.K28Q031.datum230.root
    30045 30046 30047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum228 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum228 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum229 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum229 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum230 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum230 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum230 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138655) =
      [(30045, 2), (30046, 2), (30047, 2)])

/-- Fully split scalar CSR row 138656, above 351341. -/
theorem row_138656 : ordinaryPi (FullData.A.row (138656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351341) := ⟨Elkies28.K28Q031.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138656 : Fin 149155) 351341
    Elkies28.K28Q031.datum232.translatedRoot Elkies28.K28Q031.datum233.translatedRoot Elkies28.K28Q031.datum234.translatedRoot
    Elkies28.K28Q031.datum232.exponent Elkies28.K28Q031.datum233.exponent Elkies28.K28Q031.datum234.exponent
    Elkies28.K28Q031.datum232.root Elkies28.K28Q031.datum233.root Elkies28.K28Q031.datum234.root
    30049 30050 30051
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum232 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum232 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum233 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum233 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum234 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum234 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30051, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138656) =
      [(30049, 2), (30050, 2), (30051, 2)])

/-- Fully split scalar CSR row 138657, above 351457. -/
theorem row_138657 : ordinaryPi (FullData.A.row (138657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351457) := ⟨Elkies28.K28Q031.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138657 : Fin 149155) 351457
    Elkies28.K28Q031.datum242.translatedRoot Elkies28.K28Q031.datum243.translatedRoot Elkies28.K28Q031.datum244.translatedRoot
    Elkies28.K28Q031.datum242.exponent Elkies28.K28Q031.datum243.exponent Elkies28.K28Q031.datum244.exponent
    Elkies28.K28Q031.datum242.root Elkies28.K28Q031.datum243.root Elkies28.K28Q031.datum244.root
    30059 30060 30061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum242 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum242 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum243 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum243 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum244 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum244 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138657) =
      [(30059, 2), (30060, 2), (30061, 2)])

/-- Fully split scalar CSR row 138658, above 351469. -/
theorem row_138658 : ordinaryPi (FullData.A.row (138658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351469) := ⟨Elkies28.K28Q031.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138658 : Fin 149155) 351469
    Elkies28.K28Q031.datum245.translatedRoot Elkies28.K28Q031.datum246.translatedRoot Elkies28.K28Q031.datum247.translatedRoot
    Elkies28.K28Q031.datum245.exponent Elkies28.K28Q031.datum246.exponent Elkies28.K28Q031.datum247.exponent
    Elkies28.K28Q031.datum245.root Elkies28.K28Q031.datum246.root Elkies28.K28Q031.datum247.root
    30062 30063 30064
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum245 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum245 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum246 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum246 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum247 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum247 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum247 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30064, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138658) =
      [(30062, 2), (30063, 2), (30064, 2)])

/-- Fully split scalar CSR row 138659, above 351517. -/
theorem row_138659 : ordinaryPi (FullData.A.row (138659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351517) := ⟨Elkies28.K28Q031.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138659 : Fin 149155) 351517
    Elkies28.K28Q031.datum250.translatedRoot Elkies28.K28Q031.datum251.translatedRoot Elkies28.K28Q031.datum252.translatedRoot
    Elkies28.K28Q031.datum250.exponent Elkies28.K28Q031.datum251.exponent Elkies28.K28Q031.datum252.exponent
    Elkies28.K28Q031.datum250.root Elkies28.K28Q031.datum251.root Elkies28.K28Q031.datum252.root
    30067 30068 30069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum250 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum250 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum251 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum251 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum252 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum252 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138659) =
      [(30067, 2), (30068, 2), (30069, 2)])

/-- Fully split scalar CSR row 138660, above 351529. -/
theorem row_138660 : ordinaryPi (FullData.A.row (138660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351529) := ⟨Elkies28.K28Q031.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138660 : Fin 149155) 351529
    Elkies28.K28Q031.datum253.translatedRoot Elkies28.K28Q031.datum254.translatedRoot Elkies28.K28Q031.datum255.translatedRoot
    Elkies28.K28Q031.datum253.exponent Elkies28.K28Q031.datum254.exponent Elkies28.K28Q031.datum255.exponent
    Elkies28.K28Q031.datum253.root Elkies28.K28Q031.datum254.root Elkies28.K28Q031.datum255.root
    30070 30071 30072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum253 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum253 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum254 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum254 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum255 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum255 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138660) =
      [(30070, 2), (30071, 2), (30072, 2)])

/-- Fully split scalar CSR row 138661, above 351653. -/
theorem row_138661 : ordinaryPi (FullData.A.row (138661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351653) := ⟨Elkies28.K28Q031.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138661 : Fin 149155) 351653
    Elkies28.K28Q031.datum259.translatedRoot Elkies28.K28Q031.datum260.translatedRoot Elkies28.K28Q031.datum261.translatedRoot
    Elkies28.K28Q031.datum259.exponent Elkies28.K28Q031.datum260.exponent Elkies28.K28Q031.datum261.exponent
    Elkies28.K28Q031.datum259.root Elkies28.K28Q031.datum260.root Elkies28.K28Q031.datum261.root
    30076 30077 30078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum259 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum259 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum260 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum260 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum261 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum261 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138661) =
      [(30076, 2), (30077, 2), (30078, 2)])

/-- Fully split scalar CSR row 138662, above 351751. -/
theorem row_138662 : ordinaryPi (FullData.A.row (138662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351751) := ⟨Elkies28.K28Q031.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138662 : Fin 149155) 351751
    Elkies28.K28Q031.datum267.translatedRoot Elkies28.K28Q031.datum268.translatedRoot Elkies28.K28Q031.datum269.translatedRoot
    Elkies28.K28Q031.datum267.exponent Elkies28.K28Q031.datum268.exponent Elkies28.K28Q031.datum269.exponent
    Elkies28.K28Q031.datum267.root Elkies28.K28Q031.datum268.root Elkies28.K28Q031.datum269.root
    30084 30085 30086
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum267 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum267 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum268 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum268 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum269 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum269 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30086, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138662) =
      [(30084, 2), (30085, 2), (30086, 2)])

/-- Fully split scalar CSR row 138663, above 351797. -/
theorem row_138663 : ordinaryPi (FullData.A.row (138663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351797) := ⟨Elkies28.K28Q031.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138663 : Fin 149155) 351797
    Elkies28.K28Q031.datum272.translatedRoot Elkies28.K28Q031.datum273.translatedRoot Elkies28.K28Q031.datum274.translatedRoot
    Elkies28.K28Q031.datum272.exponent Elkies28.K28Q031.datum273.exponent Elkies28.K28Q031.datum274.exponent
    Elkies28.K28Q031.datum272.root Elkies28.K28Q031.datum273.root Elkies28.K28Q031.datum274.root
    30089 30090 30091
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum272 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum272 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum273 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum273 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum274 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum274 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30091, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138663) =
      [(30089, 2), (30090, 2), (30091, 2)])

/-- Fully split scalar CSR row 138664, above 351847. -/
theorem row_138664 : ordinaryPi (FullData.A.row (138664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351847) := ⟨Elkies28.K28Q031.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138664 : Fin 149155) 351847
    Elkies28.K28Q031.datum276.translatedRoot Elkies28.K28Q031.datum277.translatedRoot Elkies28.K28Q031.datum278.translatedRoot
    Elkies28.K28Q031.datum276.exponent Elkies28.K28Q031.datum277.exponent Elkies28.K28Q031.datum278.exponent
    Elkies28.K28Q031.datum276.root Elkies28.K28Q031.datum277.root Elkies28.K28Q031.datum278.root
    30093 30094 30095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum276 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum276 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum276 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum277 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum277 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum278 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum278 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138664) =
      [(30093, 2), (30094, 2), (30095, 2)])

/-- Fully split scalar CSR row 138665, above 351971. -/
theorem row_138665 : ordinaryPi (FullData.A.row (138665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 351971) := ⟨Elkies28.K28Q031.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138665 : Fin 149155) 351971
    Elkies28.K28Q031.datum286.translatedRoot Elkies28.K28Q031.datum287.translatedRoot Elkies28.K28Q031.datum288.translatedRoot
    Elkies28.K28Q031.datum286.exponent Elkies28.K28Q031.datum287.exponent Elkies28.K28Q031.datum288.exponent
    Elkies28.K28Q031.datum286.root Elkies28.K28Q031.datum287.root Elkies28.K28Q031.datum288.root
    30103 30104 30105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum286 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum286 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum287 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum287 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum287 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum288 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum288 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum288 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138665) =
      [(30103, 2), (30104, 2), (30105, 2)])

/-- Fully split scalar CSR row 138666, above 352249. -/
theorem row_138666 : ordinaryPi (FullData.A.row (138666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 352249) := ⟨Elkies28.K28Q031.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138666 : Fin 149155) 352249
    Elkies28.K28Q031.datum305.translatedRoot Elkies28.K28Q031.datum306.translatedRoot Elkies28.K28Q031.datum307.translatedRoot
    Elkies28.K28Q031.datum305.exponent Elkies28.K28Q031.datum306.exponent Elkies28.K28Q031.datum307.exponent
    Elkies28.K28Q031.datum305.root Elkies28.K28Q031.datum306.root Elkies28.K28Q031.datum307.root
    30122 30123 30124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum305 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum305 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum306 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum306 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum307 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum307 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum307 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138666) =
      [(30122, 2), (30123, 2), (30124, 2)])

/-- Fully split scalar CSR row 138667, above 352357. -/
theorem row_138667 : ordinaryPi (FullData.A.row (138667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 352357) := ⟨Elkies28.K28Q031.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138667 : Fin 149155) 352357
    Elkies28.K28Q031.datum312.translatedRoot Elkies28.K28Q031.datum313.translatedRoot Elkies28.K28Q031.datum314.translatedRoot
    Elkies28.K28Q031.datum312.exponent Elkies28.K28Q031.datum313.exponent Elkies28.K28Q031.datum314.exponent
    Elkies28.K28Q031.datum312.root Elkies28.K28Q031.datum313.root Elkies28.K28Q031.datum314.root
    30129 30130 30131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum312 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum312 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum312 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum313 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum313 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum313 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum314 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum314 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum314 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138667) =
      [(30129, 2), (30130, 2), (30131, 2)])

/-- Fully split scalar CSR row 138668, above 352411. -/
theorem row_138668 : ordinaryPi (FullData.A.row (138668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 352411) := ⟨Elkies28.K28Q031.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138668 : Fin 149155) 352411
    Elkies28.K28Q031.datum318.translatedRoot Elkies28.K28Q031.datum319.translatedRoot Elkies28.K28Q031.datum320.translatedRoot
    Elkies28.K28Q031.datum318.exponent Elkies28.K28Q031.datum319.exponent Elkies28.K28Q031.datum320.exponent
    Elkies28.K28Q031.datum318.root Elkies28.K28Q031.datum319.root Elkies28.K28Q031.datum320.root
    30135 30136 30137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum318 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum318 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum319 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum319 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum320 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum320 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum320 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138668) =
      [(30135, 2), (30136, 2), (30137, 2)])

/-- Fully split scalar CSR row 138669, above 352421. -/
theorem row_138669 : ordinaryPi (FullData.A.row (138669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 352421) := ⟨Elkies28.K28Q031.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138669 : Fin 149155) 352421
    Elkies28.K28Q031.datum321.translatedRoot Elkies28.K28Q031.datum322.translatedRoot Elkies28.K28Q031.datum323.translatedRoot
    Elkies28.K28Q031.datum321.exponent Elkies28.K28Q031.datum322.exponent Elkies28.K28Q031.datum323.exponent
    Elkies28.K28Q031.datum321.root Elkies28.K28Q031.datum322.root Elkies28.K28Q031.datum323.root
    30138 30139 30140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum321 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum321 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum322 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum322 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum323 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum323 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138669) =
      [(30138, 2), (30139, 2), (30140, 2)])

/-- Fully split scalar CSR row 138670, above 352633. -/
theorem row_138670 : ordinaryPi (FullData.A.row (138670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 352633) := ⟨Elkies28.K28Q031.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138670 : Fin 149155) 352633
    Elkies28.K28Q031.datum334.translatedRoot Elkies28.K28Q031.datum335.translatedRoot Elkies28.K28Q031.datum336.translatedRoot
    Elkies28.K28Q031.datum334.exponent Elkies28.K28Q031.datum335.exponent Elkies28.K28Q031.datum336.exponent
    Elkies28.K28Q031.datum334.root Elkies28.K28Q031.datum335.root Elkies28.K28Q031.datum336.root
    30151 30152 30153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum334 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum334 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum335 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum335 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum336 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum336 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138670) =
      [(30151, 2), (30152, 2), (30153, 2)])

/-- Fully split scalar CSR row 138671, above 352739. -/
theorem row_138671 : ordinaryPi (FullData.A.row (138671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 352739) := ⟨Elkies28.K28Q031.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138671 : Fin 149155) 352739
    Elkies28.K28Q031.datum340.translatedRoot Elkies28.K28Q031.datum341.translatedRoot Elkies28.K28Q031.datum342.translatedRoot
    Elkies28.K28Q031.datum340.exponent Elkies28.K28Q031.datum341.exponent Elkies28.K28Q031.datum342.exponent
    Elkies28.K28Q031.datum340.root Elkies28.K28Q031.datum341.root Elkies28.K28Q031.datum342.root
    30157 30158 30159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum340 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum340 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum341 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum341 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum341 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum342 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum342 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138671) =
      [(30157, 2), (30158, 2), (30159, 2)])

/-- Fully split scalar CSR row 138672, above 352837. -/
theorem row_138672 : ordinaryPi (FullData.A.row (138672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 352837) := ⟨Elkies28.K28Q031.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138672 : Fin 149155) 352837
    Elkies28.K28Q031.datum348.translatedRoot Elkies28.K28Q031.datum349.translatedRoot Elkies28.K28Q031.datum350.translatedRoot
    Elkies28.K28Q031.datum348.exponent Elkies28.K28Q031.datum349.exponent Elkies28.K28Q031.datum350.exponent
    Elkies28.K28Q031.datum348.root Elkies28.K28Q031.datum349.root Elkies28.K28Q031.datum350.root
    30165 30166 30167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum348 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum348 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum349 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum349 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum350 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum350 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138672) =
      [(30165, 2), (30166, 2), (30167, 2)])

/-- Fully split scalar CSR row 138673, above 352883. -/
theorem row_138673 : ordinaryPi (FullData.A.row (138673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 352883) := ⟨Elkies28.K28Q031.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138673 : Fin 149155) 352883
    Elkies28.K28Q031.datum353.translatedRoot Elkies28.K28Q031.datum354.translatedRoot Elkies28.K28Q031.datum355.translatedRoot
    Elkies28.K28Q031.datum353.exponent Elkies28.K28Q031.datum354.exponent Elkies28.K28Q031.datum355.exponent
    Elkies28.K28Q031.datum353.root Elkies28.K28Q031.datum354.root Elkies28.K28Q031.datum355.root
    30170 30171 30172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum353 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum353 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum353 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum354 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum354 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum355 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum355 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138673) =
      [(30170, 2), (30171, 2), (30172, 2)])

/-- Fully split scalar CSR row 138674, above 352939. -/
theorem row_138674 : ordinaryPi (FullData.A.row (138674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 352939) := ⟨Elkies28.K28Q031.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138674 : Fin 149155) 352939
    Elkies28.K28Q031.datum358.translatedRoot Elkies28.K28Q031.datum359.translatedRoot Elkies28.K28Q031.datum360.translatedRoot
    Elkies28.K28Q031.datum358.exponent Elkies28.K28Q031.datum359.exponent Elkies28.K28Q031.datum360.exponent
    Elkies28.K28Q031.datum358.root Elkies28.K28Q031.datum359.root Elkies28.K28Q031.datum360.root
    30175 30176 30177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum358 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum358 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum358 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum359 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum359 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum360 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum360 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138674) =
      [(30175, 2), (30176, 2), (30177, 2)])

/-- Fully split scalar CSR row 138675, above 352973. -/
theorem row_138675 : ordinaryPi (FullData.A.row (138675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 352973) := ⟨Elkies28.K28Q031.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138675 : Fin 149155) 352973
    Elkies28.K28Q031.datum361.translatedRoot Elkies28.K28Q031.datum362.translatedRoot Elkies28.K28Q031.datum363.translatedRoot
    Elkies28.K28Q031.datum361.exponent Elkies28.K28Q031.datum362.exponent Elkies28.K28Q031.datum363.exponent
    Elkies28.K28Q031.datum361.root Elkies28.K28Q031.datum362.root Elkies28.K28Q031.datum363.root
    30178 30179 30180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum361 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum361 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum362 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum362 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum362 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum363 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum363 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138675) =
      [(30178, 2), (30179, 2), (30180, 2)])

/-- Fully split scalar CSR row 138676, above 353173. -/
theorem row_138676 : ordinaryPi (FullData.A.row (138676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 353173) := ⟨Elkies28.K28Q031.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138676 : Fin 149155) 353173
    Elkies28.K28Q031.datum374.translatedRoot Elkies28.K28Q031.datum375.translatedRoot Elkies28.K28Q031.datum376.translatedRoot
    Elkies28.K28Q031.datum374.exponent Elkies28.K28Q031.datum375.exponent Elkies28.K28Q031.datum376.exponent
    Elkies28.K28Q031.datum374.root Elkies28.K28Q031.datum375.root Elkies28.K28Q031.datum376.root
    30191 30192 30193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum374 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum374 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum374 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum375 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum375 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum376 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum376 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138676) =
      [(30191, 2), (30192, 2), (30193, 2)])

/-- Fully split scalar CSR row 138677, above 353333. -/
theorem row_138677 : ordinaryPi (FullData.A.row (138677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 353333) := ⟨Elkies28.K28Q031.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138677 : Fin 149155) 353333
    Elkies28.K28Q031.datum382.translatedRoot Elkies28.K28Q031.datum383.translatedRoot Elkies28.K28Q031.datum384.translatedRoot
    Elkies28.K28Q031.datum382.exponent Elkies28.K28Q031.datum383.exponent Elkies28.K28Q031.datum384.exponent
    Elkies28.K28Q031.datum382.root Elkies28.K28Q031.datum383.root Elkies28.K28Q031.datum384.root
    30199 30200 30201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum382 ∈ Elkies28.K28C150.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum382 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum383 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum383 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum384 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum384 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum384 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138677) =
      [(30199, 2), (30200, 2), (30201, 2)])

/-- Fully split scalar CSR row 138678, above 353459. -/
theorem row_138678 : ordinaryPi (FullData.A.row (138678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 353459) := ⟨Elkies28.K28Q031.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138678 : Fin 149155) 353459
    Elkies28.K28Q031.datum391.translatedRoot Elkies28.K28Q031.datum392.translatedRoot Elkies28.K28Q031.datum393.translatedRoot
    Elkies28.K28Q031.datum391.exponent Elkies28.K28Q031.datum392.exponent Elkies28.K28Q031.datum393.exponent
    Elkies28.K28Q031.datum391.root Elkies28.K28Q031.datum392.root Elkies28.K28Q031.datum393.root
    30208 30209 30210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum391 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum391 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum392 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum392 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum392 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum393 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum393 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum393 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138678) =
      [(30208, 2), (30209, 2), (30210, 2)])

/-- Fully split scalar CSR row 138679, above 353657. -/
theorem row_138679 : ordinaryPi (FullData.A.row (138679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 353657) := ⟨Elkies28.K28Q032.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138679 : Fin 149155) 353657
    Elkies28.K28Q032.datum002.translatedRoot Elkies28.K28Q032.datum003.translatedRoot Elkies28.K28Q032.datum004.translatedRoot
    Elkies28.K28Q032.datum002.exponent Elkies28.K28Q032.datum003.exponent Elkies28.K28Q032.datum004.exponent
    Elkies28.K28Q032.datum002.root Elkies28.K28Q032.datum003.root Elkies28.K28Q032.datum004.root
    30219 30220 30221
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum002 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum002 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum002 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum003 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum003 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum003 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum004 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum004 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum004 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30221, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138679) =
      [(30219, 2), (30220, 2), (30221, 2)])

/-- Fully split scalar CSR row 138680, above 353777. -/
theorem row_138680 : ordinaryPi (FullData.A.row (138680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 353777) := ⟨Elkies28.K28Q032.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138680 : Fin 149155) 353777
    Elkies28.K28Q032.datum012.translatedRoot Elkies28.K28Q032.datum013.translatedRoot Elkies28.K28Q032.datum014.translatedRoot
    Elkies28.K28Q032.datum012.exponent Elkies28.K28Q032.datum013.exponent Elkies28.K28Q032.datum014.exponent
    Elkies28.K28Q032.datum012.root Elkies28.K28Q032.datum013.root Elkies28.K28Q032.datum014.root
    30229 30230 30231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum012 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum012 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum013 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum013 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum014 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum014 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138680) =
      [(30229, 2), (30230, 2), (30231, 2)])

/-- Fully split scalar CSR row 138681, above 353891. -/
theorem row_138681 : ordinaryPi (FullData.A.row (138681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 353891) := ⟨Elkies28.K28Q032.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138681 : Fin 149155) 353891
    Elkies28.K28Q032.datum020.translatedRoot Elkies28.K28Q032.datum021.translatedRoot Elkies28.K28Q032.datum022.translatedRoot
    Elkies28.K28Q032.datum020.exponent Elkies28.K28Q032.datum021.exponent Elkies28.K28Q032.datum022.exponent
    Elkies28.K28Q032.datum020.root Elkies28.K28Q032.datum021.root Elkies28.K28Q032.datum022.root
    30237 30238 30239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum020 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum020 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum021 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum021 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum022 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum022 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum022 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138681) =
      [(30237, 2), (30238, 2), (30239, 2)])

/-- Fully split scalar CSR row 138682, above 353939. -/
theorem row_138682 : ordinaryPi (FullData.A.row (138682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 353939) := ⟨Elkies28.K28Q032.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138682 : Fin 149155) 353939
    Elkies28.K28Q032.datum026.translatedRoot Elkies28.K28Q032.datum027.translatedRoot Elkies28.K28Q032.datum028.translatedRoot
    Elkies28.K28Q032.datum026.exponent Elkies28.K28Q032.datum027.exponent Elkies28.K28Q032.datum028.exponent
    Elkies28.K28Q032.datum026.root Elkies28.K28Q032.datum027.root Elkies28.K28Q032.datum028.root
    30243 30244 30245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum026 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum026 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum026 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum027 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum027 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum027 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum028 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum028 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum028 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138682) =
      [(30243, 2), (30244, 2), (30245, 2)])

/-- Fully split scalar CSR row 138683, above 353963. -/
theorem row_138683 : ordinaryPi (FullData.A.row (138683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 353963) := ⟨Elkies28.K28Q032.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138683 : Fin 149155) 353963
    Elkies28.K28Q032.datum029.translatedRoot Elkies28.K28Q032.datum030.translatedRoot Elkies28.K28Q032.datum031.translatedRoot
    Elkies28.K28Q032.datum029.exponent Elkies28.K28Q032.datum030.exponent Elkies28.K28Q032.datum031.exponent
    Elkies28.K28Q032.datum029.root Elkies28.K28Q032.datum030.root Elkies28.K28Q032.datum031.root
    30246 30247 30248
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum029 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum029 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum029 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum030 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum030 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum030 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum031 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum031 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30248, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138683) =
      [(30246, 2), (30247, 2), (30248, 2)])

/-- Fully split scalar CSR row 138684, above 354041. -/
theorem row_138684 : ordinaryPi (FullData.A.row (138684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354041) := ⟨Elkies28.K28Q032.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138684 : Fin 149155) 354041
    Elkies28.K28Q032.datum035.translatedRoot Elkies28.K28Q032.datum036.translatedRoot Elkies28.K28Q032.datum037.translatedRoot
    Elkies28.K28Q032.datum035.exponent Elkies28.K28Q032.datum036.exponent Elkies28.K28Q032.datum037.exponent
    Elkies28.K28Q032.datum035.root Elkies28.K28Q032.datum036.root Elkies28.K28Q032.datum037.root
    30252 30253 30254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum035 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum035 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum035 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum036 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum036 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum037 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum037 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138684) =
      [(30252, 2), (30253, 2), (30254, 2)])

/-- Fully split scalar CSR row 138685, above 354047. -/
theorem row_138685 : ordinaryPi (FullData.A.row (138685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354047) := ⟨Elkies28.K28Q032.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138685 : Fin 149155) 354047
    Elkies28.K28Q032.datum038.translatedRoot Elkies28.K28Q032.datum039.translatedRoot Elkies28.K28Q032.datum040.translatedRoot
    Elkies28.K28Q032.datum038.exponent Elkies28.K28Q032.datum039.exponent Elkies28.K28Q032.datum040.exponent
    Elkies28.K28Q032.datum038.root Elkies28.K28Q032.datum039.root Elkies28.K28Q032.datum040.root
    30255 30256 30257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum038 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum038 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum039 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum039 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum040 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum040 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum040 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138685) =
      [(30255, 2), (30256, 2), (30257, 2)])

/-- Fully split scalar CSR row 138686, above 354091. -/
theorem row_138686 : ordinaryPi (FullData.A.row (138686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354091) := ⟨Elkies28.K28Q032.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138686 : Fin 149155) 354091
    Elkies28.K28Q032.datum042.translatedRoot Elkies28.K28Q032.datum043.translatedRoot Elkies28.K28Q032.datum044.translatedRoot
    Elkies28.K28Q032.datum042.exponent Elkies28.K28Q032.datum043.exponent Elkies28.K28Q032.datum044.exponent
    Elkies28.K28Q032.datum042.root Elkies28.K28Q032.datum043.root Elkies28.K28Q032.datum044.root
    30259 30260 30261
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum042 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum042 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum042 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum043 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum043 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum044 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum044 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30261, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138686) =
      [(30259, 2), (30260, 2), (30261, 2)])

/-- Fully split scalar CSR row 138687, above 354253. -/
theorem row_138687 : ordinaryPi (FullData.A.row (138687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354253) := ⟨Elkies28.K28Q032.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138687 : Fin 149155) 354253
    Elkies28.K28Q032.datum052.translatedRoot Elkies28.K28Q032.datum053.translatedRoot Elkies28.K28Q032.datum054.translatedRoot
    Elkies28.K28Q032.datum052.exponent Elkies28.K28Q032.datum053.exponent Elkies28.K28Q032.datum054.exponent
    Elkies28.K28Q032.datum052.root Elkies28.K28Q032.datum053.root Elkies28.K28Q032.datum054.root
    30269 30270 30271
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum052 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum052 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum053 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum053 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum053 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum054 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum054 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30271, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138687) =
      [(30269, 2), (30270, 2), (30271, 2)])

/-- Fully split scalar CSR row 138688, above 354377. -/
theorem row_138688 : ordinaryPi (FullData.A.row (138688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354377) := ⟨Elkies28.K28Q032.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138688 : Fin 149155) 354377
    Elkies28.K28Q032.datum064.translatedRoot Elkies28.K28Q032.datum065.translatedRoot Elkies28.K28Q032.datum066.translatedRoot
    Elkies28.K28Q032.datum064.exponent Elkies28.K28Q032.datum065.exponent Elkies28.K28Q032.datum066.exponent
    Elkies28.K28Q032.datum064.root Elkies28.K28Q032.datum065.root Elkies28.K28Q032.datum066.root
    30281 30282 30283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum064 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum064 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum065 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum065 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum066 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum066 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138688) =
      [(30281, 2), (30282, 2), (30283, 2)])

/-- Fully split scalar CSR row 138689, above 354401. -/
theorem row_138689 : ordinaryPi (FullData.A.row (138689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354401) := ⟨Elkies28.K28Q032.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138689 : Fin 149155) 354401
    Elkies28.K28Q032.datum069.translatedRoot Elkies28.K28Q032.datum070.translatedRoot Elkies28.K28Q032.datum071.translatedRoot
    Elkies28.K28Q032.datum069.exponent Elkies28.K28Q032.datum070.exponent Elkies28.K28Q032.datum071.exponent
    Elkies28.K28Q032.datum069.root Elkies28.K28Q032.datum070.root Elkies28.K28Q032.datum071.root
    30286 30287 30288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum069 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum069 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum070 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum070 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum071 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum071 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum071 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138689) =
      [(30286, 2), (30287, 2), (30288, 2)])

/-- Fully split scalar CSR row 138690, above 354479. -/
theorem row_138690 : ordinaryPi (FullData.A.row (138690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354479) := ⟨Elkies28.K28Q032.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138690 : Fin 149155) 354479
    Elkies28.K28Q032.datum076.translatedRoot Elkies28.K28Q032.datum077.translatedRoot Elkies28.K28Q032.datum078.translatedRoot
    Elkies28.K28Q032.datum076.exponent Elkies28.K28Q032.datum077.exponent Elkies28.K28Q032.datum078.exponent
    Elkies28.K28Q032.datum076.root Elkies28.K28Q032.datum077.root Elkies28.K28Q032.datum078.root
    30293 30294 30295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum076 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum076 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum077 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum077 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum078 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum078 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138690) =
      [(30293, 2), (30294, 2), (30295, 2)])

/-- Fully split scalar CSR row 138691, above 354539. -/
theorem row_138691 : ordinaryPi (FullData.A.row (138691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354539) := ⟨Elkies28.K28Q032.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138691 : Fin 149155) 354539
    Elkies28.K28Q032.datum079.translatedRoot Elkies28.K28Q032.datum080.translatedRoot Elkies28.K28Q032.datum081.translatedRoot
    Elkies28.K28Q032.datum079.exponent Elkies28.K28Q032.datum080.exponent Elkies28.K28Q032.datum081.exponent
    Elkies28.K28Q032.datum079.root Elkies28.K28Q032.datum080.root Elkies28.K28Q032.datum081.root
    30296 30297 30298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum079 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum079 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum080 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum080 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum081 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum081 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138691) =
      [(30296, 2), (30297, 2), (30298, 2)])

/-- Fully split scalar CSR row 138692, above 354587. -/
theorem row_138692 : ordinaryPi (FullData.A.row (138692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354587) := ⟨Elkies28.K28Q032.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138692 : Fin 149155) 354587
    Elkies28.K28Q032.datum083.translatedRoot Elkies28.K28Q032.datum084.translatedRoot Elkies28.K28Q032.datum085.translatedRoot
    Elkies28.K28Q032.datum083.exponent Elkies28.K28Q032.datum084.exponent Elkies28.K28Q032.datum085.exponent
    Elkies28.K28Q032.datum083.root Elkies28.K28Q032.datum084.root Elkies28.K28Q032.datum085.root
    30300 30301 30302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum083 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum083 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum084 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum084 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum085 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum085 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138692) =
      [(30300, 2), (30301, 2), (30302, 2)])

/-- Fully split scalar CSR row 138693, above 354727. -/
theorem row_138693 : ordinaryPi (FullData.A.row (138693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354727) := ⟨Elkies28.K28Q032.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138693 : Fin 149155) 354727
    Elkies28.K28Q032.datum089.translatedRoot Elkies28.K28Q032.datum090.translatedRoot Elkies28.K28Q032.datum091.translatedRoot
    Elkies28.K28Q032.datum089.exponent Elkies28.K28Q032.datum090.exponent Elkies28.K28Q032.datum091.exponent
    Elkies28.K28Q032.datum089.root Elkies28.K28Q032.datum090.root Elkies28.K28Q032.datum091.root
    30306 30307 30308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum089 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum089 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum090 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum090 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum091 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum091 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138693) =
      [(30306, 2), (30307, 2), (30308, 2)])

/-- Fully split scalar CSR row 138694, above 354763. -/
theorem row_138694 : ordinaryPi (FullData.A.row (138694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354763) := ⟨Elkies28.K28Q032.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138694 : Fin 149155) 354763
    Elkies28.K28Q032.datum094.translatedRoot Elkies28.K28Q032.datum095.translatedRoot Elkies28.K28Q032.datum096.translatedRoot
    Elkies28.K28Q032.datum094.exponent Elkies28.K28Q032.datum095.exponent Elkies28.K28Q032.datum096.exponent
    Elkies28.K28Q032.datum094.root Elkies28.K28Q032.datum095.root Elkies28.K28Q032.datum096.root
    30311 30312 30313
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum094 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum094 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum095 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum095 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum096 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum096 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30313, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138694) =
      [(30311, 2), (30312, 2), (30313, 2)])

/-- Fully split scalar CSR row 138695, above 354791. -/
theorem row_138695 : ordinaryPi (FullData.A.row (138695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354791) := ⟨Elkies28.K28Q032.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138695 : Fin 149155) 354791
    Elkies28.K28Q032.datum097.translatedRoot Elkies28.K28Q032.datum098.translatedRoot Elkies28.K28Q032.datum099.translatedRoot
    Elkies28.K28Q032.datum097.exponent Elkies28.K28Q032.datum098.exponent Elkies28.K28Q032.datum099.exponent
    Elkies28.K28Q032.datum097.root Elkies28.K28Q032.datum098.root Elkies28.K28Q032.datum099.root
    30314 30315 30316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum097 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum097 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum098 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum098 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum098 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum099 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum099 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138695) =
      [(30314, 2), (30315, 2), (30316, 2)])

/-- Fully split scalar CSR row 138696, above 354883. -/
theorem row_138696 : ordinaryPi (FullData.A.row (138696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354883) := ⟨Elkies28.K28Q032.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138696 : Fin 149155) 354883
    Elkies28.K28Q032.datum103.translatedRoot Elkies28.K28Q032.datum104.translatedRoot Elkies28.K28Q032.datum105.translatedRoot
    Elkies28.K28Q032.datum103.exponent Elkies28.K28Q032.datum104.exponent Elkies28.K28Q032.datum105.exponent
    Elkies28.K28Q032.datum103.root Elkies28.K28Q032.datum104.root Elkies28.K28Q032.datum105.root
    30320 30321 30322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum103 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum103 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum104 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum104 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum104 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum105 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum105 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum105 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138696) =
      [(30320, 2), (30321, 2), (30322, 2)])

/-- Fully split scalar CSR row 138697, above 354983. -/
theorem row_138697 : ordinaryPi (FullData.A.row (138697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 354983) := ⟨Elkies28.K28Q032.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138697 : Fin 149155) 354983
    Elkies28.K28Q032.datum110.translatedRoot Elkies28.K28Q032.datum111.translatedRoot Elkies28.K28Q032.datum112.translatedRoot
    Elkies28.K28Q032.datum110.exponent Elkies28.K28Q032.datum111.exponent Elkies28.K28Q032.datum112.exponent
    Elkies28.K28Q032.datum110.root Elkies28.K28Q032.datum111.root Elkies28.K28Q032.datum112.root
    30327 30328 30329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum110 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum110 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum111 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum111 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum112 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum112 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum112 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138697) =
      [(30327, 2), (30328, 2), (30329, 2)])

/-- Fully split scalar CSR row 138698, above 355007. -/
theorem row_138698 : ordinaryPi (FullData.A.row (138698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 355007) := ⟨Elkies28.K28Q032.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138698 : Fin 149155) 355007
    Elkies28.K28Q032.datum114.translatedRoot Elkies28.K28Q032.datum115.translatedRoot Elkies28.K28Q032.datum116.translatedRoot
    Elkies28.K28Q032.datum114.exponent Elkies28.K28Q032.datum115.exponent Elkies28.K28Q032.datum116.exponent
    Elkies28.K28Q032.datum114.root Elkies28.K28Q032.datum115.root Elkies28.K28Q032.datum116.root
    30331 30332 30333
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum114 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum114 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum115 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum115 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum116 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum116 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum116 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30333, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138698) =
      [(30331, 2), (30332, 2), (30333, 2)])

/-- Fully split scalar CSR row 138699, above 355009. -/
theorem row_138699 : ordinaryPi (FullData.A.row (138699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 355009) := ⟨Elkies28.K28Q032.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138699 : Fin 149155) 355009
    Elkies28.K28Q032.datum117.translatedRoot Elkies28.K28Q032.datum118.translatedRoot Elkies28.K28Q032.datum119.translatedRoot
    Elkies28.K28Q032.datum117.exponent Elkies28.K28Q032.datum118.exponent Elkies28.K28Q032.datum119.exponent
    Elkies28.K28Q032.datum117.root Elkies28.K28Q032.datum118.root Elkies28.K28Q032.datum119.root
    30334 30335 30336
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum117 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum117 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum117 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum118 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum118 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum118 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum119 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum119 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum119 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30336, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138699) =
      [(30334, 2), (30335, 2), (30336, 2)])

/-- Fully split scalar CSR row 138700, above 355109. -/
theorem row_138700 : ordinaryPi (FullData.A.row (138700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 355109) := ⟨Elkies28.K28Q032.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138700 : Fin 149155) 355109
    Elkies28.K28Q032.datum125.translatedRoot Elkies28.K28Q032.datum126.translatedRoot Elkies28.K28Q032.datum127.translatedRoot
    Elkies28.K28Q032.datum125.exponent Elkies28.K28Q032.datum126.exponent Elkies28.K28Q032.datum127.exponent
    Elkies28.K28Q032.datum125.root Elkies28.K28Q032.datum126.root Elkies28.K28Q032.datum127.root
    30342 30343 30344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum125 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum125 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum126 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum126 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum126 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum127 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum127 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138700) =
      [(30342, 2), (30343, 2), (30344, 2)])

/-- Fully split scalar CSR row 138701, above 355171. -/
theorem row_138701 : ordinaryPi (FullData.A.row (138701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 355171) := ⟨Elkies28.K28Q032.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138701 : Fin 149155) 355171
    Elkies28.K28Q032.datum129.translatedRoot Elkies28.K28Q032.datum130.translatedRoot Elkies28.K28Q032.datum131.translatedRoot
    Elkies28.K28Q032.datum129.exponent Elkies28.K28Q032.datum130.exponent Elkies28.K28Q032.datum131.exponent
    Elkies28.K28Q032.datum129.root Elkies28.K28Q032.datum130.root Elkies28.K28Q032.datum131.root
    30346 30347 30348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum129 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum129 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum130 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum130 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum130 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum131 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum131 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum131 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138701) =
      [(30346, 2), (30347, 2), (30348, 2)])

/-- Fully split scalar CSR row 138702, above 355211. -/
theorem row_138702 : ordinaryPi (FullData.A.row (138702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 355211) := ⟨Elkies28.K28Q032.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138702 : Fin 149155) 355211
    Elkies28.K28Q032.datum133.translatedRoot Elkies28.K28Q032.datum134.translatedRoot Elkies28.K28Q032.datum135.translatedRoot
    Elkies28.K28Q032.datum133.exponent Elkies28.K28Q032.datum134.exponent Elkies28.K28Q032.datum135.exponent
    Elkies28.K28Q032.datum133.root Elkies28.K28Q032.datum134.root Elkies28.K28Q032.datum135.root
    30350 30351 30352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum133 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum133 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum133 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum134 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum134 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum134 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum135 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum135 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138702) =
      [(30350, 2), (30351, 2), (30352, 2)])

/-- Fully split scalar CSR row 138703, above 355321. -/
theorem row_138703 : ordinaryPi (FullData.A.row (138703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 355321) := ⟨Elkies28.K28Q032.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138703 : Fin 149155) 355321
    Elkies28.K28Q032.datum137.translatedRoot Elkies28.K28Q032.datum138.translatedRoot Elkies28.K28Q032.datum139.translatedRoot
    Elkies28.K28Q032.datum137.exponent Elkies28.K28Q032.datum138.exponent Elkies28.K28Q032.datum139.exponent
    Elkies28.K28Q032.datum137.root Elkies28.K28Q032.datum138.root Elkies28.K28Q032.datum139.root
    30354 30355 30356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum137 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum137 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum138 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum138 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum139 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum139 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138703) =
      [(30354, 2), (30355, 2), (30356, 2)])

/-- Fully split scalar CSR row 138704, above 355541. -/
theorem row_138704 : ordinaryPi (FullData.A.row (138704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 355541) := ⟨Elkies28.K28Q032.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138704 : Fin 149155) 355541
    Elkies28.K28Q032.datum153.translatedRoot Elkies28.K28Q032.datum154.translatedRoot Elkies28.K28Q032.datum155.translatedRoot
    Elkies28.K28Q032.datum153.exponent Elkies28.K28Q032.datum154.exponent Elkies28.K28Q032.datum155.exponent
    Elkies28.K28Q032.datum153.root Elkies28.K28Q032.datum154.root Elkies28.K28Q032.datum155.root
    30370 30371 30372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum153 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum153 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum153 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum154 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum154 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum155 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum155 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138704) =
      [(30370, 2), (30371, 2), (30372, 2)])

/-- Fully split scalar CSR row 138705, above 355591. -/
theorem row_138705 : ordinaryPi (FullData.A.row (138705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 355591) := ⟨Elkies28.K28Q032.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138705 : Fin 149155) 355591
    Elkies28.K28Q032.datum159.translatedRoot Elkies28.K28Q032.datum160.translatedRoot Elkies28.K28Q032.datum161.translatedRoot
    Elkies28.K28Q032.datum159.exponent Elkies28.K28Q032.datum160.exponent Elkies28.K28Q032.datum161.exponent
    Elkies28.K28Q032.datum159.root Elkies28.K28Q032.datum160.root Elkies28.K28Q032.datum161.root
    30376 30377 30378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum159 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum159 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum160 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum160 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum161 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum161 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138705) =
      [(30376, 2), (30377, 2), (30378, 2)])

/-- Fully split scalar CSR row 138706, above 355721. -/
theorem row_138706 : ordinaryPi (FullData.A.row (138706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 355721) := ⟨Elkies28.K28Q032.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138706 : Fin 149155) 355721
    Elkies28.K28Q032.datum168.translatedRoot Elkies28.K28Q032.datum169.translatedRoot Elkies28.K28Q032.datum170.translatedRoot
    Elkies28.K28Q032.datum168.exponent Elkies28.K28Q032.datum169.exponent Elkies28.K28Q032.datum170.exponent
    Elkies28.K28Q032.datum168.root Elkies28.K28Q032.datum169.root Elkies28.K28Q032.datum170.root
    30385 30386 30387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum168 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum168 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum168 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum169 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum169 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum170 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum170 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum170 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138706) =
      [(30385, 2), (30386, 2), (30387, 2)])

/-- Fully split scalar CSR row 138707, above 355777. -/
theorem row_138707 : ordinaryPi (FullData.A.row (138707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 355777) := ⟨Elkies28.K28Q032.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138707 : Fin 149155) 355777
    Elkies28.K28Q032.datum173.translatedRoot Elkies28.K28Q032.datum174.translatedRoot Elkies28.K28Q032.datum175.translatedRoot
    Elkies28.K28Q032.datum173.exponent Elkies28.K28Q032.datum174.exponent Elkies28.K28Q032.datum175.exponent
    Elkies28.K28Q032.datum173.root Elkies28.K28Q032.datum174.root Elkies28.K28Q032.datum175.root
    30390 30391 30392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum173 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum173 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum174 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum174 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum175 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum175 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138707) =
      [(30390, 2), (30391, 2), (30392, 2)])

/-- Fully split scalar CSR row 138708, above 355853. -/
theorem row_138708 : ordinaryPi (FullData.A.row (138708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 355853) := ⟨Elkies28.K28Q032.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138708 : Fin 149155) 355853
    Elkies28.K28Q032.datum182.translatedRoot Elkies28.K28Q032.datum183.translatedRoot Elkies28.K28Q032.datum184.translatedRoot
    Elkies28.K28Q032.datum182.exponent Elkies28.K28Q032.datum183.exponent Elkies28.K28Q032.datum184.exponent
    Elkies28.K28Q032.datum182.root Elkies28.K28Q032.datum183.root Elkies28.K28Q032.datum184.root
    30399 30400 30401
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum182 ∈ Elkies28.K28C151.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum182 ∈ Elkies28.K28T00N018.rawData := by
        rw [Elkies28.K28T00N018.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum183 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum183 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum184 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum184 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum184 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30401, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138708) =
      [(30399, 2), (30400, 2), (30401, 2)])

/-- Fully split scalar CSR row 138709, above 355913. -/
theorem row_138709 : ordinaryPi (FullData.A.row (138709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 355913) := ⟨Elkies28.K28Q032.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138709 : Fin 149155) 355913
    Elkies28.K28Q032.datum187.translatedRoot Elkies28.K28Q032.datum188.translatedRoot Elkies28.K28Q032.datum189.translatedRoot
    Elkies28.K28Q032.datum187.exponent Elkies28.K28Q032.datum188.exponent Elkies28.K28Q032.datum189.exponent
    Elkies28.K28Q032.datum187.root Elkies28.K28Q032.datum188.root Elkies28.K28Q032.datum189.root
    30404 30405 30406
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum187 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum187 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum187 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum188 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum188 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum188 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum189 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum189 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30406, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138709) =
      [(30404, 2), (30405, 2), (30406, 2)])

/-- Fully split scalar CSR row 138710, above 356093. -/
theorem row_138710 : ordinaryPi (FullData.A.row (138710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 356093) := ⟨Elkies28.K28Q032.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138710 : Fin 149155) 356093
    Elkies28.K28Q032.datum193.translatedRoot Elkies28.K28Q032.datum194.translatedRoot Elkies28.K28Q032.datum195.translatedRoot
    Elkies28.K28Q032.datum193.exponent Elkies28.K28Q032.datum194.exponent Elkies28.K28Q032.datum195.exponent
    Elkies28.K28Q032.datum193.root Elkies28.K28Q032.datum194.root Elkies28.K28Q032.datum195.root
    30410 30411 30412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum193 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum193 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum194 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum194 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum195 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum195 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138710) =
      [(30410, 2), (30411, 2), (30412, 2)])

/-- Fully split scalar CSR row 138711, above 356129. -/
theorem row_138711 : ordinaryPi (FullData.A.row (138711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 356129) := ⟨Elkies28.K28Q032.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138711 : Fin 149155) 356129
    Elkies28.K28Q032.datum199.translatedRoot Elkies28.K28Q032.datum200.translatedRoot Elkies28.K28Q032.datum201.translatedRoot
    Elkies28.K28Q032.datum199.exponent Elkies28.K28Q032.datum200.exponent Elkies28.K28Q032.datum201.exponent
    Elkies28.K28Q032.datum199.root Elkies28.K28Q032.datum200.root Elkies28.K28Q032.datum201.root
    30416 30417 30418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum199 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum199 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum200 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum200 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum201 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum201 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138711) =
      [(30416, 2), (30417, 2), (30418, 2)])

/-- Fully split scalar CSR row 138712, above 356137. -/
theorem row_138712 : ordinaryPi (FullData.A.row (138712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 356137) := ⟨Elkies28.K28Q032.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138712 : Fin 149155) 356137
    Elkies28.K28Q032.datum202.translatedRoot Elkies28.K28Q032.datum203.translatedRoot Elkies28.K28Q032.datum204.translatedRoot
    Elkies28.K28Q032.datum202.exponent Elkies28.K28Q032.datum203.exponent Elkies28.K28Q032.datum204.exponent
    Elkies28.K28Q032.datum202.root Elkies28.K28Q032.datum203.root Elkies28.K28Q032.datum204.root
    30419 30420 30421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum202 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum202 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum203 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum203 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum204 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum204 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum204 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138712) =
      [(30419, 2), (30420, 2), (30421, 2)])

/-- Fully split scalar CSR row 138713, above 356143. -/
theorem row_138713 : ordinaryPi (FullData.A.row (138713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 356143) := ⟨Elkies28.K28Q032.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138713 : Fin 149155) 356143
    Elkies28.K28Q032.datum206.translatedRoot Elkies28.K28Q032.datum207.translatedRoot Elkies28.K28Q032.datum208.translatedRoot
    Elkies28.K28Q032.datum206.exponent Elkies28.K28Q032.datum207.exponent Elkies28.K28Q032.datum208.exponent
    Elkies28.K28Q032.datum206.root Elkies28.K28Q032.datum207.root Elkies28.K28Q032.datum208.root
    30423 30424 30425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum206 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum206 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum207 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum207 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum208 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum208 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138713) =
      [(30423, 2), (30424, 2), (30425, 2)])

/-- Fully split scalar CSR row 138714, above 356197. -/
theorem row_138714 : ordinaryPi (FullData.A.row (138714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 356197) := ⟨Elkies28.K28Q032.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138714 : Fin 149155) 356197
    Elkies28.K28Q032.datum210.translatedRoot Elkies28.K28Q032.datum211.translatedRoot Elkies28.K28Q032.datum212.translatedRoot
    Elkies28.K28Q032.datum210.exponent Elkies28.K28Q032.datum211.exponent Elkies28.K28Q032.datum212.exponent
    Elkies28.K28Q032.datum210.root Elkies28.K28Q032.datum211.root Elkies28.K28Q032.datum212.root
    30427 30428 30429
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum210 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum210 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum211 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum211 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum212 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum212 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30429, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138714) =
      [(30427, 2), (30428, 2), (30429, 2)])

/-- Fully split scalar CSR row 138715, above 356327. -/
theorem row_138715 : ordinaryPi (FullData.A.row (138715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 356327) := ⟨Elkies28.K28Q032.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138715 : Fin 149155) 356327
    Elkies28.K28Q032.datum217.translatedRoot Elkies28.K28Q032.datum218.translatedRoot Elkies28.K28Q032.datum219.translatedRoot
    Elkies28.K28Q032.datum217.exponent Elkies28.K28Q032.datum218.exponent Elkies28.K28Q032.datum219.exponent
    Elkies28.K28Q032.datum217.root Elkies28.K28Q032.datum218.root Elkies28.K28Q032.datum219.root
    30434 30435 30436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum217 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum217 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum218 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum218 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum219 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum219 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138715) =
      [(30434, 2), (30435, 2), (30436, 2)])

/-- Fully split scalar CSR row 138716, above 356399. -/
theorem row_138716 : ordinaryPi (FullData.A.row (138716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 356399) := ⟨Elkies28.K28Q032.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138716 : Fin 149155) 356399
    Elkies28.K28Q032.datum222.translatedRoot Elkies28.K28Q032.datum223.translatedRoot Elkies28.K28Q032.datum224.translatedRoot
    Elkies28.K28Q032.datum222.exponent Elkies28.K28Q032.datum223.exponent Elkies28.K28Q032.datum224.exponent
    Elkies28.K28Q032.datum222.root Elkies28.K28Q032.datum223.root Elkies28.K28Q032.datum224.root
    30439 30440 30441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum222 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum222 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum223 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum223 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum224 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum224 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138716) =
      [(30439, 2), (30440, 2), (30441, 2)])

/-- Fully split scalar CSR row 138717, above 356453. -/
theorem row_138717 : ordinaryPi (FullData.A.row (138717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 356453) := ⟨Elkies28.K28Q032.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138717 : Fin 149155) 356453
    Elkies28.K28Q032.datum227.translatedRoot Elkies28.K28Q032.datum228.translatedRoot Elkies28.K28Q032.datum229.translatedRoot
    Elkies28.K28Q032.datum227.exponent Elkies28.K28Q032.datum228.exponent Elkies28.K28Q032.datum229.exponent
    Elkies28.K28Q032.datum227.root Elkies28.K28Q032.datum228.root Elkies28.K28Q032.datum229.root
    30444 30445 30446
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum227 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum227 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum228 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum228 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum229 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum229 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30446, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138717) =
      [(30444, 2), (30445, 2), (30446, 2)])

/-- Fully split scalar CSR row 138718, above 356821. -/
theorem row_138718 : ordinaryPi (FullData.A.row (138718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 356821) := ⟨Elkies28.K28Q032.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138718 : Fin 149155) 356821
    Elkies28.K28Q032.datum242.translatedRoot Elkies28.K28Q032.datum243.translatedRoot Elkies28.K28Q032.datum244.translatedRoot
    Elkies28.K28Q032.datum242.exponent Elkies28.K28Q032.datum243.exponent Elkies28.K28Q032.datum244.exponent
    Elkies28.K28Q032.datum242.root Elkies28.K28Q032.datum243.root Elkies28.K28Q032.datum244.root
    30459 30460 30461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum242 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum242 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum243 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum243 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum244 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum244 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138718) =
      [(30459, 2), (30460, 2), (30461, 2)])

/-- Fully split scalar CSR row 138719, above 356969. -/
theorem row_138719 : ordinaryPi (FullData.A.row (138719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 356969) := ⟨Elkies28.K28Q032.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138719 : Fin 149155) 356969
    Elkies28.K28Q032.datum251.translatedRoot Elkies28.K28Q032.datum252.translatedRoot Elkies28.K28Q032.datum253.translatedRoot
    Elkies28.K28Q032.datum251.exponent Elkies28.K28Q032.datum252.exponent Elkies28.K28Q032.datum253.exponent
    Elkies28.K28Q032.datum251.root Elkies28.K28Q032.datum252.root Elkies28.K28Q032.datum253.root
    30468 30469 30470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum251 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum251 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum252 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum252 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum253 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum253 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138719) =
      [(30468, 2), (30469, 2), (30470, 2)])

/-- Fully split scalar CSR row 138720, above 356999. -/
theorem row_138720 : ordinaryPi (FullData.A.row (138720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 356999) := ⟨Elkies28.K28Q032.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138720 : Fin 149155) 356999
    Elkies28.K28Q032.datum256.translatedRoot Elkies28.K28Q032.datum257.translatedRoot Elkies28.K28Q032.datum258.translatedRoot
    Elkies28.K28Q032.datum256.exponent Elkies28.K28Q032.datum257.exponent Elkies28.K28Q032.datum258.exponent
    Elkies28.K28Q032.datum256.root Elkies28.K28Q032.datum257.root Elkies28.K28Q032.datum258.root
    30473 30474 30475
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum256 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum256 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum257 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum257 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum258 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum258 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30475, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138720) =
      [(30473, 2), (30474, 2), (30475, 2)])

/-- Fully split scalar CSR row 138721, above 357031. -/
theorem row_138721 : ordinaryPi (FullData.A.row (138721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 357031) := ⟨Elkies28.K28Q032.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138721 : Fin 149155) 357031
    Elkies28.K28Q032.datum259.translatedRoot Elkies28.K28Q032.datum260.translatedRoot Elkies28.K28Q032.datum261.translatedRoot
    Elkies28.K28Q032.datum259.exponent Elkies28.K28Q032.datum260.exponent Elkies28.K28Q032.datum261.exponent
    Elkies28.K28Q032.datum259.root Elkies28.K28Q032.datum260.root Elkies28.K28Q032.datum261.root
    30476 30477 30478
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum259 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum259 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum260 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum260 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum261 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum261 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30478, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138721) =
      [(30476, 2), (30477, 2), (30478, 2)])

/-- Fully split scalar CSR row 138722, above 357109. -/
theorem row_138722 : ordinaryPi (FullData.A.row (138722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 357109) := ⟨Elkies28.K28Q032.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138722 : Fin 149155) 357109
    Elkies28.K28Q032.datum267.translatedRoot Elkies28.K28Q032.datum268.translatedRoot Elkies28.K28Q032.datum269.translatedRoot
    Elkies28.K28Q032.datum267.exponent Elkies28.K28Q032.datum268.exponent Elkies28.K28Q032.datum269.exponent
    Elkies28.K28Q032.datum267.root Elkies28.K28Q032.datum268.root Elkies28.K28Q032.datum269.root
    30484 30485 30486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum267 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum267 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum268 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum268 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum269 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum269 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138722) =
      [(30484, 2), (30485, 2), (30486, 2)])

/-- Fully split scalar CSR row 138723, above 357197. -/
theorem row_138723 : ordinaryPi (FullData.A.row (138723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 357197) := ⟨Elkies28.K28Q032.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138723 : Fin 149155) 357197
    Elkies28.K28Q032.datum272.translatedRoot Elkies28.K28Q032.datum273.translatedRoot Elkies28.K28Q032.datum274.translatedRoot
    Elkies28.K28Q032.datum272.exponent Elkies28.K28Q032.datum273.exponent Elkies28.K28Q032.datum274.exponent
    Elkies28.K28Q032.datum272.root Elkies28.K28Q032.datum273.root Elkies28.K28Q032.datum274.root
    30489 30490 30491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum272 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum272 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum273 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum273 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum274 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum274 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138723) =
      [(30489, 2), (30490, 2), (30491, 2)])

/-- Fully split scalar CSR row 138724, above 357239. -/
theorem row_138724 : ordinaryPi (FullData.A.row (138724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 357239) := ⟨Elkies28.K28Q032.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138724 : Fin 149155) 357239
    Elkies28.K28Q032.datum277.translatedRoot Elkies28.K28Q032.datum278.translatedRoot Elkies28.K28Q032.datum279.translatedRoot
    Elkies28.K28Q032.datum277.exponent Elkies28.K28Q032.datum278.exponent Elkies28.K28Q032.datum279.exponent
    Elkies28.K28Q032.datum277.root Elkies28.K28Q032.datum278.root Elkies28.K28Q032.datum279.root
    30494 30495 30496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum277 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum277 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum278 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum278 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum279 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum279 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138724) =
      [(30494, 2), (30495, 2), (30496, 2)])

/-- Fully split scalar CSR row 138725, above 357293. -/
theorem row_138725 : ordinaryPi (FullData.A.row (138725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 357293) := ⟨Elkies28.K28Q032.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138725 : Fin 149155) 357293
    Elkies28.K28Q032.datum283.translatedRoot Elkies28.K28Q032.datum284.translatedRoot Elkies28.K28Q032.datum285.translatedRoot
    Elkies28.K28Q032.datum283.exponent Elkies28.K28Q032.datum284.exponent Elkies28.K28Q032.datum285.exponent
    Elkies28.K28Q032.datum283.root Elkies28.K28Q032.datum284.root Elkies28.K28Q032.datum285.root
    30500 30501 30502
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum283 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum283 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum284 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum284 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum285 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum285 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum285 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30502, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138725) =
      [(30500, 2), (30501, 2), (30502, 2)])

/-- Fully split scalar CSR row 138726, above 357389. -/
theorem row_138726 : ordinaryPi (FullData.A.row (138726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 357389) := ⟨Elkies28.K28Q032.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138726 : Fin 149155) 357389
    Elkies28.K28Q032.datum289.translatedRoot Elkies28.K28Q032.datum290.translatedRoot Elkies28.K28Q032.datum291.translatedRoot
    Elkies28.K28Q032.datum289.exponent Elkies28.K28Q032.datum290.exponent Elkies28.K28Q032.datum291.exponent
    Elkies28.K28Q032.datum289.root Elkies28.K28Q032.datum290.root Elkies28.K28Q032.datum291.root
    30506 30507 30508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum289 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum289 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum289 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum290 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum290 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum290 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum291 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum291 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138726) =
      [(30506, 2), (30507, 2), (30508, 2)])

/-- Fully split scalar CSR row 138727, above 357563. -/
theorem row_138727 : ordinaryPi (FullData.A.row (138727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 357563) := ⟨Elkies28.K28Q032.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138727 : Fin 149155) 357563
    Elkies28.K28Q032.datum299.translatedRoot Elkies28.K28Q032.datum300.translatedRoot Elkies28.K28Q032.datum301.translatedRoot
    Elkies28.K28Q032.datum299.exponent Elkies28.K28Q032.datum300.exponent Elkies28.K28Q032.datum301.exponent
    Elkies28.K28Q032.datum299.root Elkies28.K28Q032.datum300.root Elkies28.K28Q032.datum301.root
    30516 30517 30518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum299 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum299 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum299 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum300 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum300 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum300 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum301 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum301 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138727) =
      [(30516, 2), (30517, 2), (30518, 2)])

/-- Fully split scalar CSR row 138728, above 357583. -/
theorem row_138728 : ordinaryPi (FullData.A.row (138728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 357583) := ⟨Elkies28.K28Q032.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138728 : Fin 149155) 357583
    Elkies28.K28Q032.datum303.translatedRoot Elkies28.K28Q032.datum304.translatedRoot Elkies28.K28Q032.datum305.translatedRoot
    Elkies28.K28Q032.datum303.exponent Elkies28.K28Q032.datum304.exponent Elkies28.K28Q032.datum305.exponent
    Elkies28.K28Q032.datum303.root Elkies28.K28Q032.datum304.root Elkies28.K28Q032.datum305.root
    30520 30521 30522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum303 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum303 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum304 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum304 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum305 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum305 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138728) =
      [(30520, 2), (30521, 2), (30522, 2)])

/-- Fully split scalar CSR row 138729, above 357611. -/
theorem row_138729 : ordinaryPi (FullData.A.row (138729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 357611) := ⟨Elkies28.K28Q032.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138729 : Fin 149155) 357611
    Elkies28.K28Q032.datum308.translatedRoot Elkies28.K28Q032.datum309.translatedRoot Elkies28.K28Q032.datum310.translatedRoot
    Elkies28.K28Q032.datum308.exponent Elkies28.K28Q032.datum309.exponent Elkies28.K28Q032.datum310.exponent
    Elkies28.K28Q032.datum308.root Elkies28.K28Q032.datum309.root Elkies28.K28Q032.datum310.root
    30525 30526 30527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum308 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum308 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum309 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum309 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum310 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum310 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138729) =
      [(30525, 2), (30526, 2), (30527, 2)])

/-- Fully split scalar CSR row 138730, above 357767. -/
theorem row_138730 : ordinaryPi (FullData.A.row (138730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 357767) := ⟨Elkies28.K28Q032.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138730 : Fin 149155) 357767
    Elkies28.K28Q032.datum321.translatedRoot Elkies28.K28Q032.datum322.translatedRoot Elkies28.K28Q032.datum323.translatedRoot
    Elkies28.K28Q032.datum321.exponent Elkies28.K28Q032.datum322.exponent Elkies28.K28Q032.datum323.exponent
    Elkies28.K28Q032.datum321.root Elkies28.K28Q032.datum322.root Elkies28.K28Q032.datum323.root
    30538 30539 30540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum321 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum321 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum322 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum322 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum323 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum323 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138730) =
      [(30538, 2), (30539, 2), (30540, 2)])

/-- Fully split scalar CSR row 138731, above 357781. -/
theorem row_138731 : ordinaryPi (FullData.A.row (138731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 357781) := ⟨Elkies28.K28Q032.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138731 : Fin 149155) 357781
    Elkies28.K28Q032.datum324.translatedRoot Elkies28.K28Q032.datum325.translatedRoot Elkies28.K28Q032.datum326.translatedRoot
    Elkies28.K28Q032.datum324.exponent Elkies28.K28Q032.datum325.exponent Elkies28.K28Q032.datum326.exponent
    Elkies28.K28Q032.datum324.root Elkies28.K28Q032.datum325.root Elkies28.K28Q032.datum326.root
    30541 30542 30543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum324 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum324 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum325 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum325 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum326 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum326 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum326 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138731) =
      [(30541, 2), (30542, 2), (30543, 2)])

/-- Fully split scalar CSR row 138732, above 357809. -/
theorem row_138732 : ordinaryPi (FullData.A.row (138732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 357809) := ⟨Elkies28.K28Q032.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138732 : Fin 149155) 357809
    Elkies28.K28Q032.datum329.translatedRoot Elkies28.K28Q032.datum330.translatedRoot Elkies28.K28Q032.datum331.translatedRoot
    Elkies28.K28Q032.datum329.exponent Elkies28.K28Q032.datum330.exponent Elkies28.K28Q032.datum331.exponent
    Elkies28.K28Q032.datum329.root Elkies28.K28Q032.datum330.root Elkies28.K28Q032.datum331.root
    30546 30547 30548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum329 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum329 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum330 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum330 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum331 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum331 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138732) =
      [(30546, 2), (30547, 2), (30548, 2)])

/-- Fully split scalar CSR row 138733, above 358159. -/
theorem row_138733 : ordinaryPi (FullData.A.row (138733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358159) := ⟨Elkies28.K28Q032.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138733 : Fin 149155) 358159
    Elkies28.K28Q032.datum344.translatedRoot Elkies28.K28Q032.datum345.translatedRoot Elkies28.K28Q032.datum346.translatedRoot
    Elkies28.K28Q032.datum344.exponent Elkies28.K28Q032.datum345.exponent Elkies28.K28Q032.datum346.exponent
    Elkies28.K28Q032.datum344.root Elkies28.K28Q032.datum345.root Elkies28.K28Q032.datum346.root
    30561 30562 30563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum344 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum344 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum345 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum345 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum346 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum346 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138733) =
      [(30561, 2), (30562, 2), (30563, 2)])

/-- Fully split scalar CSR row 138734, above 358213. -/
theorem row_138734 : ordinaryPi (FullData.A.row (138734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358213) := ⟨Elkies28.K28Q032.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138734 : Fin 149155) 358213
    Elkies28.K28Q032.datum349.translatedRoot Elkies28.K28Q032.datum350.translatedRoot Elkies28.K28Q032.datum351.translatedRoot
    Elkies28.K28Q032.datum349.exponent Elkies28.K28Q032.datum350.exponent Elkies28.K28Q032.datum351.exponent
    Elkies28.K28Q032.datum349.root Elkies28.K28Q032.datum350.root Elkies28.K28Q032.datum351.root
    30566 30567 30568
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum349 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum349 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum350 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum350 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum351 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum351 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30568, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138734) =
      [(30566, 2), (30567, 2), (30568, 2)])

/-- Fully split scalar CSR row 138735, above 358229. -/
theorem row_138735 : ordinaryPi (FullData.A.row (138735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358229) := ⟨Elkies28.K28Q032.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138735 : Fin 149155) 358229
    Elkies28.K28Q032.datum354.translatedRoot Elkies28.K28Q032.datum355.translatedRoot Elkies28.K28Q032.datum356.translatedRoot
    Elkies28.K28Q032.datum354.exponent Elkies28.K28Q032.datum355.exponent Elkies28.K28Q032.datum356.exponent
    Elkies28.K28Q032.datum354.root Elkies28.K28Q032.datum355.root Elkies28.K28Q032.datum356.root
    30571 30572 30573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum354 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum354 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum355 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum355 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum356 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum356 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138735) =
      [(30571, 2), (30572, 2), (30573, 2)])

/-- Fully split scalar CSR row 138736, above 358243. -/
theorem row_138736 : ordinaryPi (FullData.A.row (138736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358243) := ⟨Elkies28.K28Q032.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138736 : Fin 149155) 358243
    Elkies28.K28Q032.datum357.translatedRoot Elkies28.K28Q032.datum358.translatedRoot Elkies28.K28Q032.datum359.translatedRoot
    Elkies28.K28Q032.datum357.exponent Elkies28.K28Q032.datum358.exponent Elkies28.K28Q032.datum359.exponent
    Elkies28.K28Q032.datum357.root Elkies28.K28Q032.datum358.root Elkies28.K28Q032.datum359.root
    30574 30575 30576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum357 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum357 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum358 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum358 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum358 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum359 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum359 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138736) =
      [(30574, 2), (30575, 2), (30576, 2)])

/-- Fully split scalar CSR row 138737, above 358291. -/
theorem row_138737 : ordinaryPi (FullData.A.row (138737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358291) := ⟨Elkies28.K28Q032.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138737 : Fin 149155) 358291
    Elkies28.K28Q032.datum362.translatedRoot Elkies28.K28Q032.datum363.translatedRoot Elkies28.K28Q032.datum364.translatedRoot
    Elkies28.K28Q032.datum362.exponent Elkies28.K28Q032.datum363.exponent Elkies28.K28Q032.datum364.exponent
    Elkies28.K28Q032.datum362.root Elkies28.K28Q032.datum363.root Elkies28.K28Q032.datum364.root
    30579 30580 30581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum362 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum362 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum362 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum363 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum363 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum364 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum364 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum364 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138737) =
      [(30579, 2), (30580, 2), (30581, 2)])

/-- Fully split scalar CSR row 138738, above 358331. -/
theorem row_138738 : ordinaryPi (FullData.A.row (138738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358331) := ⟨Elkies28.K28Q032.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138738 : Fin 149155) 358331
    Elkies28.K28Q032.datum368.translatedRoot Elkies28.K28Q032.datum369.translatedRoot Elkies28.K28Q032.datum370.translatedRoot
    Elkies28.K28Q032.datum368.exponent Elkies28.K28Q032.datum369.exponent Elkies28.K28Q032.datum370.exponent
    Elkies28.K28Q032.datum368.root Elkies28.K28Q032.datum369.root Elkies28.K28Q032.datum370.root
    30585 30586 30587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum368 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum368 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum368 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum369 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum369 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum369 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum370 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum370 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum370 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138738) =
      [(30585, 2), (30586, 2), (30587, 2)])

/-- Fully split scalar CSR row 138739, above 358373. -/
theorem row_138739 : ordinaryPi (FullData.A.row (138739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358373) := ⟨Elkies28.K28Q032.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138739 : Fin 149155) 358373
    Elkies28.K28Q032.datum371.translatedRoot Elkies28.K28Q032.datum372.translatedRoot Elkies28.K28Q032.datum373.translatedRoot
    Elkies28.K28Q032.datum371.exponent Elkies28.K28Q032.datum372.exponent Elkies28.K28Q032.datum373.exponent
    Elkies28.K28Q032.datum371.root Elkies28.K28Q032.datum372.root Elkies28.K28Q032.datum373.root
    30588 30589 30590
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum371 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum371 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum372 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum372 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum373 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum373 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30590, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138739) =
      [(30588, 2), (30589, 2), (30590, 2)])

/-- Fully split scalar CSR row 138740, above 358571. -/
theorem row_138740 : ordinaryPi (FullData.A.row (138740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358571) := ⟨Elkies28.K28Q032.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138740 : Fin 149155) 358571
    Elkies28.K28Q032.datum381.translatedRoot Elkies28.K28Q032.datum382.translatedRoot Elkies28.K28Q032.datum383.translatedRoot
    Elkies28.K28Q032.datum381.exponent Elkies28.K28Q032.datum382.exponent Elkies28.K28Q032.datum383.exponent
    Elkies28.K28Q032.datum381.root Elkies28.K28Q032.datum382.root Elkies28.K28Q032.datum383.root
    30598 30599 30600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum381 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum381 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum382 ∈ Elkies28.K28C152.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum382 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum383 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum383 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138740) =
      [(30598, 2), (30599, 2), (30600, 2)])

/-- Fully split scalar CSR row 138741, above 358573. -/
theorem row_138741 : ordinaryPi (FullData.A.row (138741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358573) := ⟨Elkies28.K28Q032.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138741 : Fin 149155) 358573
    Elkies28.K28Q032.datum384.translatedRoot Elkies28.K28Q032.datum385.translatedRoot Elkies28.K28Q032.datum386.translatedRoot
    Elkies28.K28Q032.datum384.exponent Elkies28.K28Q032.datum385.exponent Elkies28.K28Q032.datum386.exponent
    Elkies28.K28Q032.datum384.root Elkies28.K28Q032.datum385.root Elkies28.K28Q032.datum386.root
    30601 30602 30603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum384 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum384 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum384 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum385 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum385 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum386 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum386 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138741) =
      [(30601, 2), (30602, 2), (30603, 2)])

/-- Fully split scalar CSR row 138742, above 358597. -/
theorem row_138742 : ordinaryPi (FullData.A.row (138742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358597) := ⟨Elkies28.K28Q032.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138742 : Fin 149155) 358597
    Elkies28.K28Q032.datum388.translatedRoot Elkies28.K28Q032.datum389.translatedRoot Elkies28.K28Q032.datum390.translatedRoot
    Elkies28.K28Q032.datum388.exponent Elkies28.K28Q032.datum389.exponent Elkies28.K28Q032.datum390.exponent
    Elkies28.K28Q032.datum388.root Elkies28.K28Q032.datum389.root Elkies28.K28Q032.datum390.root
    30605 30606 30607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum388 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum388 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum389 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum389 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum390 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum390 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138742) =
      [(30605, 2), (30606, 2), (30607, 2)])

/-- Fully split scalar CSR row 138743, above 358613. -/
theorem row_138743 : ordinaryPi (FullData.A.row (138743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358613) := ⟨Elkies28.K28Q032.datum392.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138743 : Fin 149155) 358613
    Elkies28.K28Q032.datum392.translatedRoot Elkies28.K28Q032.datum393.translatedRoot Elkies28.K28Q032.datum394.translatedRoot
    Elkies28.K28Q032.datum392.exponent Elkies28.K28Q032.datum393.exponent Elkies28.K28Q032.datum394.exponent
    Elkies28.K28Q032.datum392.root Elkies28.K28Q032.datum393.root Elkies28.K28Q032.datum394.root
    30609 30610 30611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum392 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum392 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum392 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum393 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum393 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum393 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum394 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum394 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum394 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138743) =
      [(30609, 2), (30610, 2), (30611, 2)])

/-- Fully split scalar CSR row 138744, above 358711. -/
theorem row_138744 : ordinaryPi (FullData.A.row (138744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358711) := ⟨Elkies28.K28Q033.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138744 : Fin 149155) 358711
    Elkies28.K28Q033.datum001.translatedRoot Elkies28.K28Q033.datum002.translatedRoot Elkies28.K28Q033.datum003.translatedRoot
    Elkies28.K28Q033.datum001.exponent Elkies28.K28Q033.datum002.exponent Elkies28.K28Q033.datum003.exponent
    Elkies28.K28Q033.datum001.root Elkies28.K28Q033.datum002.root Elkies28.K28Q033.datum003.root
    30618 30619 30620
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum001 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum001 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum002 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum002 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum002 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum003 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum003 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum003 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30620, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138744) =
      [(30618, 2), (30619, 2), (30620, 2)])

/-- Fully split scalar CSR row 138745, above 358769. -/
theorem row_138745 : ordinaryPi (FullData.A.row (138745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 358769) := ⟨Elkies28.K28Q033.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138745 : Fin 149155) 358769
    Elkies28.K28Q033.datum007.translatedRoot Elkies28.K28Q033.datum008.translatedRoot Elkies28.K28Q033.datum009.translatedRoot
    Elkies28.K28Q033.datum007.exponent Elkies28.K28Q033.datum008.exponent Elkies28.K28Q033.datum009.exponent
    Elkies28.K28Q033.datum007.root Elkies28.K28Q033.datum008.root Elkies28.K28Q033.datum009.root
    30624 30625 30626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum007 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum007 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum008 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum008 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum009 ∈ Elkies28.K28C153.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum009 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨30626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138745) =
      [(30624, 2), (30625, 2), (30626, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
