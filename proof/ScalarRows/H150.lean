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
/-- Fully split scalar CSR row 148646, above 1158887. -/
theorem row_148646 : ordinaryPi (FullData.A.row (148646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158887) := ⟨Elkies28.K28Z042.datum433.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148646 : Fin 149155) 1158887
    Elkies28.K28Z042.datum433.translatedRoot Elkies28.K28Z042.datum434.translatedRoot Elkies28.K28Z042.datum435.translatedRoot
    Elkies28.K28Z042.datum433.exponent Elkies28.K28Z042.datum434.exponent Elkies28.K28Z042.datum435.exponent
    Elkies28.K28Z042.datum433.root Elkies28.K28Z042.datum434.root Elkies28.K28Z042.datum435.root
    89850 89851 89852
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum433 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum433 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum433 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum434 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum434 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum434 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum435 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum435 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum435 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89852, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148646) =
      [(89850, 2), (89851, 2), (89852, 2)])

/-- Fully split scalar CSR row 148647, above 1158961. -/
theorem row_148647 : ordinaryPi (FullData.A.row (148647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1158961) := ⟨Elkies28.K28Z042.datum438.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148647 : Fin 149155) 1158961
    Elkies28.K28Z042.datum438.translatedRoot Elkies28.K28Z042.datum439.translatedRoot Elkies28.K28Z042.datum440.translatedRoot
    Elkies28.K28Z042.datum438.exponent Elkies28.K28Z042.datum439.exponent Elkies28.K28Z042.datum440.exponent
    Elkies28.K28Z042.datum438.root Elkies28.K28Z042.datum439.root Elkies28.K28Z042.datum440.root
    89855 89856 89857
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum438 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum438 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum438 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum439 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum439 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum439 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum440 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum440 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum440 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89857, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148647) =
      [(89855, 2), (89856, 2), (89857, 2)])

/-- Fully split scalar CSR row 148648, above 1159027. -/
theorem row_148648 : ordinaryPi (FullData.A.row (148648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1159027) := ⟨Elkies28.K28Z042.datum445.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148648 : Fin 149155) 1159027
    Elkies28.K28Z042.datum445.translatedRoot Elkies28.K28Z042.datum446.translatedRoot Elkies28.K28Z042.datum447.translatedRoot
    Elkies28.K28Z042.datum445.exponent Elkies28.K28Z042.datum446.exponent Elkies28.K28Z042.datum447.exponent
    Elkies28.K28Z042.datum445.root Elkies28.K28Z042.datum446.root Elkies28.K28Z042.datum447.root
    89862 89863 89864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum445 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum445 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum445 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum446 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum446 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum446 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum447 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum447 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum447 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148648) =
      [(89862, 2), (89863, 2), (89864, 2)])

/-- Fully split scalar CSR row 148649, above 1159087. -/
theorem row_148649 : ordinaryPi (FullData.A.row (148649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1159087) := ⟨Elkies28.K28Z042.datum451.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148649 : Fin 149155) 1159087
    Elkies28.K28Z042.datum451.translatedRoot Elkies28.K28Z042.datum452.translatedRoot Elkies28.K28Z042.datum453.translatedRoot
    Elkies28.K28Z042.datum451.exponent Elkies28.K28Z042.datum452.exponent Elkies28.K28Z042.datum453.exponent
    Elkies28.K28Z042.datum451.root Elkies28.K28Z042.datum452.root Elkies28.K28Z042.datum453.root
    89868 89869 89870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum451 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum451 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum451 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum452 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum452 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum452 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum453 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum453 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum453 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148649) =
      [(89868, 2), (89869, 2), (89870, 2)])

/-- Fully split scalar CSR row 148650, above 1159153. -/
theorem row_148650 : ordinaryPi (FullData.A.row (148650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1159153) := ⟨Elkies28.K28Z042.datum456.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148650 : Fin 149155) 1159153
    Elkies28.K28Z042.datum456.translatedRoot Elkies28.K28Z042.datum457.translatedRoot Elkies28.K28Z042.datum458.translatedRoot
    Elkies28.K28Z042.datum456.exponent Elkies28.K28Z042.datum457.exponent Elkies28.K28Z042.datum458.exponent
    Elkies28.K28Z042.datum456.root Elkies28.K28Z042.datum457.root Elkies28.K28Z042.datum458.root
    89873 89874 89875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum456 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum456 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum456 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum457 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum457 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum457 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum458 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum458 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum458 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148650) =
      [(89873, 2), (89874, 2), (89875, 2)])

/-- Fully split scalar CSR row 148651, above 1159201. -/
theorem row_148651 : ordinaryPi (FullData.A.row (148651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1159201) := ⟨Elkies28.K28Z042.datum462.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148651 : Fin 149155) 1159201
    Elkies28.K28Z042.datum462.translatedRoot Elkies28.K28Z042.datum463.translatedRoot Elkies28.K28Z042.datum464.translatedRoot
    Elkies28.K28Z042.datum462.exponent Elkies28.K28Z042.datum463.exponent Elkies28.K28Z042.datum464.exponent
    Elkies28.K28Z042.datum462.root Elkies28.K28Z042.datum463.root Elkies28.K28Z042.datum464.root
    89879 89880 89881
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum462 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum462 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum462 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum463 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum463 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum463 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum464 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum464 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum464 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89881, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148651) =
      [(89879, 2), (89880, 2), (89881, 2)])

/-- Fully split scalar CSR row 148652, above 1159303. -/
theorem row_148652 : ordinaryPi (FullData.A.row (148652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1159303) := ⟨Elkies28.K28Z042.datum469.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148652 : Fin 149155) 1159303
    Elkies28.K28Z042.datum469.translatedRoot Elkies28.K28Z042.datum470.translatedRoot Elkies28.K28Z042.datum471.translatedRoot
    Elkies28.K28Z042.datum469.exponent Elkies28.K28Z042.datum470.exponent Elkies28.K28Z042.datum471.exponent
    Elkies28.K28Z042.datum469.root Elkies28.K28Z042.datum470.root Elkies28.K28Z042.datum471.root
    89886 89887 89888
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum469 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum469 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum469 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum470 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum470 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum470 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum471 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum471 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum471 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89888, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148652) =
      [(89886, 2), (89887, 2), (89888, 2)])

/-- Fully split scalar CSR row 148653, above 1159337. -/
theorem row_148653 : ordinaryPi (FullData.A.row (148653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1159337) := ⟨Elkies28.K28Z042.datum472.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148653 : Fin 149155) 1159337
    Elkies28.K28Z042.datum472.translatedRoot Elkies28.K28Z042.datum473.translatedRoot Elkies28.K28Z042.datum474.translatedRoot
    Elkies28.K28Z042.datum472.exponent Elkies28.K28Z042.datum473.exponent Elkies28.K28Z042.datum474.exponent
    Elkies28.K28Z042.datum472.root Elkies28.K28Z042.datum473.root Elkies28.K28Z042.datum474.root
    89889 89890 89891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum472 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum472 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum472 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum473 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum473 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum473 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum474 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum474 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum474 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148653) =
      [(89889, 2), (89890, 2), (89891, 2)])

/-- Fully split scalar CSR row 148654, above 1159397. -/
theorem row_148654 : ordinaryPi (FullData.A.row (148654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1159397) := ⟨Elkies28.K28Z042.datum478.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148654 : Fin 149155) 1159397
    Elkies28.K28Z042.datum478.translatedRoot Elkies28.K28Z042.datum479.translatedRoot Elkies28.K28Z042.datum480.translatedRoot
    Elkies28.K28Z042.datum478.exponent Elkies28.K28Z042.datum479.exponent Elkies28.K28Z042.datum480.exponent
    Elkies28.K28Z042.datum478.root Elkies28.K28Z042.datum479.root Elkies28.K28Z042.datum480.root
    89895 89896 89897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum478 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum478 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum478 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum479 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum479 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum479 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum480 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum480 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum480 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148654) =
      [(89895, 2), (89896, 2), (89897, 2)])

/-- Fully split scalar CSR row 148655, above 1159447. -/
theorem row_148655 : ordinaryPi (FullData.A.row (148655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1159447) := ⟨Elkies28.K28Z042.datum483.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148655 : Fin 149155) 1159447
    Elkies28.K28Z042.datum483.translatedRoot Elkies28.K28Z042.datum484.translatedRoot Elkies28.K28Z042.datum485.translatedRoot
    Elkies28.K28Z042.datum483.exponent Elkies28.K28Z042.datum484.exponent Elkies28.K28Z042.datum485.exponent
    Elkies28.K28Z042.datum483.root Elkies28.K28Z042.datum484.root Elkies28.K28Z042.datum485.root
    89900 89901 89902
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum483 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum483 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum483 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum484 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum484 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum484 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum485 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum485 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum485 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89902, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148655) =
      [(89900, 2), (89901, 2), (89902, 2)])

/-- Fully split scalar CSR row 148656, above 1159861. -/
theorem row_148656 : ordinaryPi (FullData.A.row (148656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1159861) := ⟨Elkies28.K28Z042.datum499.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148656 : Fin 149155) 1159861
    Elkies28.K28Z042.datum499.translatedRoot Elkies28.K28Z042.datum500.translatedRoot Elkies28.K28Z042.datum501.translatedRoot
    Elkies28.K28Z042.datum499.exponent Elkies28.K28Z042.datum500.exponent Elkies28.K28Z042.datum501.exponent
    Elkies28.K28Z042.datum499.root Elkies28.K28Z042.datum500.root Elkies28.K28Z042.datum501.root
    89916 89917 89918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum499 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum499 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum499 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum500 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum500 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum500 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum501 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum501 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum501 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148656) =
      [(89916, 2), (89917, 2), (89918, 2)])

/-- Fully split scalar CSR row 148657, above 1159909. -/
theorem row_148657 : ordinaryPi (FullData.A.row (148657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1159909) := ⟨Elkies28.K28Z042.datum504.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148657 : Fin 149155) 1159909
    Elkies28.K28Z042.datum504.translatedRoot Elkies28.K28Z042.datum505.translatedRoot Elkies28.K28Z042.datum506.translatedRoot
    Elkies28.K28Z042.datum504.exponent Elkies28.K28Z042.datum505.exponent Elkies28.K28Z042.datum506.exponent
    Elkies28.K28Z042.datum504.root Elkies28.K28Z042.datum505.root Elkies28.K28Z042.datum506.root
    89921 89922 89923
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum504 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum504 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum504 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum505 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum505 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum505 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum506 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum506 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum506 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89923, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148657) =
      [(89921, 2), (89922, 2), (89923, 2)])

/-- Fully split scalar CSR row 148658, above 1159981. -/
theorem row_148658 : ordinaryPi (FullData.A.row (148658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1159981) := ⟨Elkies28.K28Z042.datum508.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148658 : Fin 149155) 1159981
    Elkies28.K28Z042.datum508.translatedRoot Elkies28.K28Z042.datum509.translatedRoot Elkies28.K28Z042.datum510.translatedRoot
    Elkies28.K28Z042.datum508.exponent Elkies28.K28Z042.datum509.exponent Elkies28.K28Z042.datum510.exponent
    Elkies28.K28Z042.datum508.root Elkies28.K28Z042.datum509.root Elkies28.K28Z042.datum510.root
    89925 89926 89927
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum508 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum508 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum508 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum509 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum509 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum509 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum510 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum510 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum510 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89927, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148658) =
      [(89925, 2), (89926, 2), (89927, 2)])

/-- Fully split scalar CSR row 148659, above 1159993. -/
theorem row_148659 : ordinaryPi (FullData.A.row (148659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1159993) := ⟨Elkies28.K28Z042.datum511.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148659 : Fin 149155) 1159993
    Elkies28.K28Z042.datum511.translatedRoot Elkies28.K28Z042.datum512.translatedRoot Elkies28.K28Z042.datum513.translatedRoot
    Elkies28.K28Z042.datum511.exponent Elkies28.K28Z042.datum512.exponent Elkies28.K28Z042.datum513.exponent
    Elkies28.K28Z042.datum511.root Elkies28.K28Z042.datum512.root Elkies28.K28Z042.datum513.root
    89928 89929 89930
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum511 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum511 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum511 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum512 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum512 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum512 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum513 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum513 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum513 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89930, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148659) =
      [(89928, 2), (89929, 2), (89930, 2)])

/-- Fully split scalar CSR row 148660, above 1160039. -/
theorem row_148660 : ordinaryPi (FullData.A.row (148660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160039) := ⟨Elkies28.K28Z042.datum516.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148660 : Fin 149155) 1160039
    Elkies28.K28Z042.datum516.translatedRoot Elkies28.K28Z042.datum517.translatedRoot Elkies28.K28Z042.datum518.translatedRoot
    Elkies28.K28Z042.datum516.exponent Elkies28.K28Z042.datum517.exponent Elkies28.K28Z042.datum518.exponent
    Elkies28.K28Z042.datum516.root Elkies28.K28Z042.datum517.root Elkies28.K28Z042.datum518.root
    89933 89934 89935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum516 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum516 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum516 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum517 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum517 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum517 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum518 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum518 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum518 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148660) =
      [(89933, 2), (89934, 2), (89935, 2)])

/-- Fully split scalar CSR row 148661, above 1160147. -/
theorem row_148661 : ordinaryPi (FullData.A.row (148661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160147) := ⟨Elkies28.K28Z042.datum523.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148661 : Fin 149155) 1160147
    Elkies28.K28Z042.datum523.translatedRoot Elkies28.K28Z042.datum524.translatedRoot Elkies28.K28Z042.datum525.translatedRoot
    Elkies28.K28Z042.datum523.exponent Elkies28.K28Z042.datum524.exponent Elkies28.K28Z042.datum525.exponent
    Elkies28.K28Z042.datum523.root Elkies28.K28Z042.datum524.root Elkies28.K28Z042.datum525.root
    89940 89941 89942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum523 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum523 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum523 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum524 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum524 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum524 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum525 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum525 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum525 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148661) =
      [(89940, 2), (89941, 2), (89942, 2)])

/-- Fully split scalar CSR row 148662, above 1160213. -/
theorem row_148662 : ordinaryPi (FullData.A.row (148662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160213) := ⟨Elkies28.K28Z042.datum528.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148662 : Fin 149155) 1160213
    Elkies28.K28Z042.datum528.translatedRoot Elkies28.K28Z042.datum529.translatedRoot Elkies28.K28Z042.datum530.translatedRoot
    Elkies28.K28Z042.datum528.exponent Elkies28.K28Z042.datum529.exponent Elkies28.K28Z042.datum530.exponent
    Elkies28.K28Z042.datum528.root Elkies28.K28Z042.datum529.root Elkies28.K28Z042.datum530.root
    89945 89946 89947
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum528 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum528 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum528 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum529 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum529 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum529 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum530 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum530 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum530 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89947, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148662) =
      [(89945, 2), (89946, 2), (89947, 2)])

/-- Fully split scalar CSR row 148663, above 1160279. -/
theorem row_148663 : ordinaryPi (FullData.A.row (148663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160279) := ⟨Elkies28.K28Z042.datum534.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148663 : Fin 149155) 1160279
    Elkies28.K28Z042.datum534.translatedRoot Elkies28.K28Z042.datum535.translatedRoot Elkies28.K28Z042.datum536.translatedRoot
    Elkies28.K28Z042.datum534.exponent Elkies28.K28Z042.datum535.exponent Elkies28.K28Z042.datum536.exponent
    Elkies28.K28Z042.datum534.root Elkies28.K28Z042.datum535.root Elkies28.K28Z042.datum536.root
    89951 89952 89953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum534 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum534 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum534 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum535 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum535 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum535 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum536 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum536 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum536 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148663) =
      [(89951, 2), (89952, 2), (89953, 2)])

/-- Fully split scalar CSR row 148664, above 1160297. -/
theorem row_148664 : ordinaryPi (FullData.A.row (148664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160297) := ⟨Elkies28.K28Z042.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148664 : Fin 149155) 1160297
    Elkies28.K28Z042.datum537.translatedRoot Elkies28.K28Z042.datum538.translatedRoot Elkies28.K28Z042.datum539.translatedRoot
    Elkies28.K28Z042.datum537.exponent Elkies28.K28Z042.datum538.exponent Elkies28.K28Z042.datum539.exponent
    Elkies28.K28Z042.datum537.root Elkies28.K28Z042.datum538.root Elkies28.K28Z042.datum539.root
    89954 89955 89956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum537 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum537 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum537 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum538 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum538 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum538 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum539 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum539 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum539 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148664) =
      [(89954, 2), (89955, 2), (89956, 2)])

/-- Fully split scalar CSR row 148665, above 1160309. -/
theorem row_148665 : ordinaryPi (FullData.A.row (148665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160309) := ⟨Elkies28.K28Z042.datum541.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148665 : Fin 149155) 1160309
    Elkies28.K28Z042.datum541.translatedRoot Elkies28.K28Z042.datum542.translatedRoot Elkies28.K28Z042.datum543.translatedRoot
    Elkies28.K28Z042.datum541.exponent Elkies28.K28Z042.datum542.exponent Elkies28.K28Z042.datum543.exponent
    Elkies28.K28Z042.datum541.root Elkies28.K28Z042.datum542.root Elkies28.K28Z042.datum543.root
    89958 89959 89960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum541 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum541 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum541 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum542 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum542 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum542 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum543 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum543 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum543 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148665) =
      [(89958, 2), (89959, 2), (89960, 2)])

/-- Fully split scalar CSR row 148666, above 1160447. -/
theorem row_148666 : ordinaryPi (FullData.A.row (148666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160447) := ⟨Elkies28.K28Z042.datum550.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148666 : Fin 149155) 1160447
    Elkies28.K28Z042.datum550.translatedRoot Elkies28.K28Z042.datum551.translatedRoot Elkies28.K28Z042.datum552.translatedRoot
    Elkies28.K28Z042.datum550.exponent Elkies28.K28Z042.datum551.exponent Elkies28.K28Z042.datum552.exponent
    Elkies28.K28Z042.datum550.root Elkies28.K28Z042.datum551.root Elkies28.K28Z042.datum552.root
    89967 89968 89969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum550 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum550 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum550 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum551 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum551 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum551 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum552 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum552 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum552 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148666) =
      [(89967, 2), (89968, 2), (89969, 2)])

/-- Fully split scalar CSR row 148667, above 1160479. -/
theorem row_148667 : ordinaryPi (FullData.A.row (148667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160479) := ⟨Elkies28.K28Z042.datum556.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148667 : Fin 149155) 1160479
    Elkies28.K28Z042.datum556.translatedRoot Elkies28.K28Z042.datum557.translatedRoot Elkies28.K28Z042.datum558.translatedRoot
    Elkies28.K28Z042.datum556.exponent Elkies28.K28Z042.datum557.exponent Elkies28.K28Z042.datum558.exponent
    Elkies28.K28Z042.datum556.root Elkies28.K28Z042.datum557.root Elkies28.K28Z042.datum558.root
    89973 89974 89975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum556 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum556 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum556 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum557 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum557 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum557 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum558 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum558 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum558 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148667) =
      [(89973, 2), (89974, 2), (89975, 2)])

/-- Fully split scalar CSR row 148668, above 1160567. -/
theorem row_148668 : ordinaryPi (FullData.A.row (148668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160567) := ⟨Elkies28.K28Z042.datum562.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148668 : Fin 149155) 1160567
    Elkies28.K28Z042.datum562.translatedRoot Elkies28.K28Z042.datum563.translatedRoot Elkies28.K28Z042.datum564.translatedRoot
    Elkies28.K28Z042.datum562.exponent Elkies28.K28Z042.datum563.exponent Elkies28.K28Z042.datum564.exponent
    Elkies28.K28Z042.datum562.root Elkies28.K28Z042.datum563.root Elkies28.K28Z042.datum564.root
    89979 89980 89981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum562 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum562 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum562 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum563 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum563 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum563 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum564 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum564 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum564 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148668) =
      [(89979, 2), (89980, 2), (89981, 2)])

/-- Fully split scalar CSR row 148669, above 1160569. -/
theorem row_148669 : ordinaryPi (FullData.A.row (148669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160569) := ⟨Elkies28.K28Z042.datum565.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148669 : Fin 149155) 1160569
    Elkies28.K28Z042.datum565.translatedRoot Elkies28.K28Z042.datum566.translatedRoot Elkies28.K28Z042.datum567.translatedRoot
    Elkies28.K28Z042.datum565.exponent Elkies28.K28Z042.datum566.exponent Elkies28.K28Z042.datum567.exponent
    Elkies28.K28Z042.datum565.root Elkies28.K28Z042.datum566.root Elkies28.K28Z042.datum567.root
    89982 89983 89984
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum565 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum565 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum565 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum566 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum566 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum566 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum567 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum567 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum567 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89984, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148669) =
      [(89982, 2), (89983, 2), (89984, 2)])

/-- Fully split scalar CSR row 148670, above 1160639. -/
theorem row_148670 : ordinaryPi (FullData.A.row (148670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160639) := ⟨Elkies28.K28Z042.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148670 : Fin 149155) 1160639
    Elkies28.K28Z042.datum571.translatedRoot Elkies28.K28Z042.datum572.translatedRoot Elkies28.K28Z042.datum573.translatedRoot
    Elkies28.K28Z042.datum571.exponent Elkies28.K28Z042.datum572.exponent Elkies28.K28Z042.datum573.exponent
    Elkies28.K28Z042.datum571.root Elkies28.K28Z042.datum572.root Elkies28.K28Z042.datum573.root
    89988 89989 89990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum571 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum571 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum571 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum572 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum572 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum572 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum573 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum573 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum573 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148670) =
      [(89988, 2), (89989, 2), (89990, 2)])

/-- Fully split scalar CSR row 148671, above 1160839. -/
theorem row_148671 : ordinaryPi (FullData.A.row (148671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160839) := ⟨Elkies28.K28Z042.datum578.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148671 : Fin 149155) 1160839
    Elkies28.K28Z042.datum578.translatedRoot Elkies28.K28Z042.datum579.translatedRoot Elkies28.K28Z042.datum580.translatedRoot
    Elkies28.K28Z042.datum578.exponent Elkies28.K28Z042.datum579.exponent Elkies28.K28Z042.datum580.exponent
    Elkies28.K28Z042.datum578.root Elkies28.K28Z042.datum579.root Elkies28.K28Z042.datum580.root
    89995 89996 89997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum578 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum578 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum578 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum579 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum579 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum579 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum580 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum580 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum580 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148671) =
      [(89995, 2), (89996, 2), (89997, 2)])

/-- Fully split scalar CSR row 148672, above 1160903. -/
theorem row_148672 : ordinaryPi (FullData.A.row (148672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160903) := ⟨Elkies28.K28Z042.datum582.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148672 : Fin 149155) 1160903
    Elkies28.K28Z042.datum582.translatedRoot Elkies28.K28Z042.datum583.translatedRoot Elkies28.K28Z042.datum584.translatedRoot
    Elkies28.K28Z042.datum582.exponent Elkies28.K28Z042.datum583.exponent Elkies28.K28Z042.datum584.exponent
    Elkies28.K28Z042.datum582.root Elkies28.K28Z042.datum583.root Elkies28.K28Z042.datum584.root
    89999 90000 90001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum582 ∈ Elkies28.K28C449.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum582 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum582 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨89999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum583 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum583 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum583 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum584 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum584 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum584 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148672) =
      [(89999, 2), (90000, 2), (90001, 2)])

/-- Fully split scalar CSR row 148673, above 1160941. -/
theorem row_148673 : ordinaryPi (FullData.A.row (148673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160941) := ⟨Elkies28.K28Z042.datum587.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148673 : Fin 149155) 1160941
    Elkies28.K28Z042.datum587.translatedRoot Elkies28.K28Z042.datum588.translatedRoot Elkies28.K28Z042.datum589.translatedRoot
    Elkies28.K28Z042.datum587.exponent Elkies28.K28Z042.datum588.exponent Elkies28.K28Z042.datum589.exponent
    Elkies28.K28Z042.datum587.root Elkies28.K28Z042.datum588.root Elkies28.K28Z042.datum589.root
    90004 90005 90006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum587 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum587 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum587 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum588 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum588 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum588 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum589 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum589 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum589 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148673) =
      [(90004, 2), (90005, 2), (90006, 2)])

/-- Fully split scalar CSR row 148674, above 1160953. -/
theorem row_148674 : ordinaryPi (FullData.A.row (148674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160953) := ⟨Elkies28.K28Z042.datum590.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148674 : Fin 149155) 1160953
    Elkies28.K28Z042.datum590.translatedRoot Elkies28.K28Z042.datum591.translatedRoot Elkies28.K28Z042.datum592.translatedRoot
    Elkies28.K28Z042.datum590.exponent Elkies28.K28Z042.datum591.exponent Elkies28.K28Z042.datum592.exponent
    Elkies28.K28Z042.datum590.root Elkies28.K28Z042.datum591.root Elkies28.K28Z042.datum592.root
    90007 90008 90009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum590 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum590 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum590 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum591 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum591 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum591 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum592 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum592 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum592 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148674) =
      [(90007, 2), (90008, 2), (90009, 2)])

/-- Fully split scalar CSR row 148675, above 1160983. -/
theorem row_148675 : ordinaryPi (FullData.A.row (148675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1160983) := ⟨Elkies28.K28Z042.datum594.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148675 : Fin 149155) 1160983
    Elkies28.K28Z042.datum594.translatedRoot Elkies28.K28Z042.datum595.translatedRoot Elkies28.K28Z042.datum596.translatedRoot
    Elkies28.K28Z042.datum594.exponent Elkies28.K28Z042.datum595.exponent Elkies28.K28Z042.datum596.exponent
    Elkies28.K28Z042.datum594.root Elkies28.K28Z042.datum595.root Elkies28.K28Z042.datum596.root
    90011 90012 90013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum594 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum594 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum594 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum595 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum595 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum595 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum596 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum596 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum596 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148675) =
      [(90011, 2), (90012, 2), (90013, 2)])

/-- Fully split scalar CSR row 148676, above 1161011. -/
theorem row_148676 : ordinaryPi (FullData.A.row (148676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161011) := ⟨Elkies28.K28Z042.datum600.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148676 : Fin 149155) 1161011
    Elkies28.K28Z042.datum600.translatedRoot Elkies28.K28Z042.datum601.translatedRoot Elkies28.K28Z042.datum602.translatedRoot
    Elkies28.K28Z042.datum600.exponent Elkies28.K28Z042.datum601.exponent Elkies28.K28Z042.datum602.exponent
    Elkies28.K28Z042.datum600.root Elkies28.K28Z042.datum601.root Elkies28.K28Z042.datum602.root
    90017 90018 90019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum600 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum600 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum600 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum601 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum601 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum601 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum602 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum602 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum602 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148676) =
      [(90017, 2), (90018, 2), (90019, 2)])

/-- Fully split scalar CSR row 148677, above 1161101. -/
theorem row_148677 : ordinaryPi (FullData.A.row (148677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161101) := ⟨Elkies28.K28Z042.datum607.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148677 : Fin 149155) 1161101
    Elkies28.K28Z042.datum607.translatedRoot Elkies28.K28Z042.datum608.translatedRoot Elkies28.K28Z042.datum609.translatedRoot
    Elkies28.K28Z042.datum607.exponent Elkies28.K28Z042.datum608.exponent Elkies28.K28Z042.datum609.exponent
    Elkies28.K28Z042.datum607.root Elkies28.K28Z042.datum608.root Elkies28.K28Z042.datum609.root
    90024 90025 90026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum607 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum607 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum607 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum608 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum608 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum608 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum609 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum609 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum609 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148677) =
      [(90024, 2), (90025, 2), (90026, 2)])

/-- Fully split scalar CSR row 148678, above 1161217. -/
theorem row_148678 : ordinaryPi (FullData.A.row (148678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161217) := ⟨Elkies28.K28Z042.datum615.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148678 : Fin 149155) 1161217
    Elkies28.K28Z042.datum615.translatedRoot Elkies28.K28Z042.datum616.translatedRoot Elkies28.K28Z042.datum617.translatedRoot
    Elkies28.K28Z042.datum615.exponent Elkies28.K28Z042.datum616.exponent Elkies28.K28Z042.datum617.exponent
    Elkies28.K28Z042.datum615.root Elkies28.K28Z042.datum616.root Elkies28.K28Z042.datum617.root
    90032 90033 90034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum615 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum615 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum615 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum616 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum616 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum616 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum617 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum617 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum617 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148678) =
      [(90032, 2), (90033, 2), (90034, 2)])

/-- Fully split scalar CSR row 148679, above 1161227. -/
theorem row_148679 : ordinaryPi (FullData.A.row (148679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161227) := ⟨Elkies28.K28Z042.datum618.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148679 : Fin 149155) 1161227
    Elkies28.K28Z042.datum618.translatedRoot Elkies28.K28Z042.datum619.translatedRoot Elkies28.K28Z042.datum620.translatedRoot
    Elkies28.K28Z042.datum618.exponent Elkies28.K28Z042.datum619.exponent Elkies28.K28Z042.datum620.exponent
    Elkies28.K28Z042.datum618.root Elkies28.K28Z042.datum619.root Elkies28.K28Z042.datum620.root
    90035 90036 90037
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum618 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum618 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum618 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum619 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum619 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum619 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum620 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum620 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum620 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90037, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148679) =
      [(90035, 2), (90036, 2), (90037, 2)])

/-- Fully split scalar CSR row 148680, above 1161233. -/
theorem row_148680 : ordinaryPi (FullData.A.row (148680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161233) := ⟨Elkies28.K28Z042.datum621.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148680 : Fin 149155) 1161233
    Elkies28.K28Z042.datum621.translatedRoot Elkies28.K28Z042.datum622.translatedRoot Elkies28.K28Z042.datum623.translatedRoot
    Elkies28.K28Z042.datum621.exponent Elkies28.K28Z042.datum622.exponent Elkies28.K28Z042.datum623.exponent
    Elkies28.K28Z042.datum621.root Elkies28.K28Z042.datum622.root Elkies28.K28Z042.datum623.root
    90038 90039 90040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum621 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum621 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum621 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum622 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum622 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum622 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum623 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum623 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum623 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148680) =
      [(90038, 2), (90039, 2), (90040, 2)])

/-- Fully split scalar CSR row 148681, above 1161239. -/
theorem row_148681 : ordinaryPi (FullData.A.row (148681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161239) := ⟨Elkies28.K28Z042.datum624.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148681 : Fin 149155) 1161239
    Elkies28.K28Z042.datum624.translatedRoot Elkies28.K28Z042.datum625.translatedRoot Elkies28.K28Z042.datum626.translatedRoot
    Elkies28.K28Z042.datum624.exponent Elkies28.K28Z042.datum625.exponent Elkies28.K28Z042.datum626.exponent
    Elkies28.K28Z042.datum624.root Elkies28.K28Z042.datum625.root Elkies28.K28Z042.datum626.root
    90041 90042 90043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum624 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum624 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum624 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum625 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum625 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum625 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum626 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum626 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum626 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148681) =
      [(90041, 2), (90042, 2), (90043, 2)])

/-- Fully split scalar CSR row 148682, above 1161241. -/
theorem row_148682 : ordinaryPi (FullData.A.row (148682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161241) := ⟨Elkies28.K28Z042.datum627.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148682 : Fin 149155) 1161241
    Elkies28.K28Z042.datum627.translatedRoot Elkies28.K28Z042.datum628.translatedRoot Elkies28.K28Z042.datum629.translatedRoot
    Elkies28.K28Z042.datum627.exponent Elkies28.K28Z042.datum628.exponent Elkies28.K28Z042.datum629.exponent
    Elkies28.K28Z042.datum627.root Elkies28.K28Z042.datum628.root Elkies28.K28Z042.datum629.root
    90044 90045 90046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum627 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum627 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum627 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum628 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum628 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum628 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum629 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum629 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum629 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148682) =
      [(90044, 2), (90045, 2), (90046, 2)])

/-- Fully split scalar CSR row 148683, above 1161481. -/
theorem row_148683 : ordinaryPi (FullData.A.row (148683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161481) := ⟨Elkies28.K28Z042.datum637.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148683 : Fin 149155) 1161481
    Elkies28.K28Z042.datum637.translatedRoot Elkies28.K28Z042.datum638.translatedRoot Elkies28.K28Z042.datum639.translatedRoot
    Elkies28.K28Z042.datum637.exponent Elkies28.K28Z042.datum638.exponent Elkies28.K28Z042.datum639.exponent
    Elkies28.K28Z042.datum637.root Elkies28.K28Z042.datum638.root Elkies28.K28Z042.datum639.root
    90054 90055 90056
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum637 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum637 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum637 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum638 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum638 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum638 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum639 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum639 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum639 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90056, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148683) =
      [(90054, 2), (90055, 2), (90056, 2)])

/-- Fully split scalar CSR row 148684, above 1161493. -/
theorem row_148684 : ordinaryPi (FullData.A.row (148684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161493) := ⟨Elkies28.K28Z042.datum641.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148684 : Fin 149155) 1161493
    Elkies28.K28Z042.datum641.translatedRoot Elkies28.K28Z042.datum642.translatedRoot Elkies28.K28Z042.datum643.translatedRoot
    Elkies28.K28Z042.datum641.exponent Elkies28.K28Z042.datum642.exponent Elkies28.K28Z042.datum643.exponent
    Elkies28.K28Z042.datum641.root Elkies28.K28Z042.datum642.root Elkies28.K28Z042.datum643.root
    90058 90059 90060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum641 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum641 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum641 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum642 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum642 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum642 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum643 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum643 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum643 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148684) =
      [(90058, 2), (90059, 2), (90060, 2)])

/-- Fully split scalar CSR row 148685, above 1161499. -/
theorem row_148685 : ordinaryPi (FullData.A.row (148685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161499) := ⟨Elkies28.K28Z042.datum644.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148685 : Fin 149155) 1161499
    Elkies28.K28Z042.datum644.translatedRoot Elkies28.K28Z042.datum645.translatedRoot Elkies28.K28Z042.datum646.translatedRoot
    Elkies28.K28Z042.datum644.exponent Elkies28.K28Z042.datum645.exponent Elkies28.K28Z042.datum646.exponent
    Elkies28.K28Z042.datum644.root Elkies28.K28Z042.datum645.root Elkies28.K28Z042.datum646.root
    90061 90062 90063
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum644 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum644 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum644 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum645 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum645 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum645 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum646 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum646 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum646 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90063, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148685) =
      [(90061, 2), (90062, 2), (90063, 2)])

/-- Fully split scalar CSR row 148686, above 1161509. -/
theorem row_148686 : ordinaryPi (FullData.A.row (148686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161509) := ⟨Elkies28.K28Z042.datum647.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148686 : Fin 149155) 1161509
    Elkies28.K28Z042.datum647.translatedRoot Elkies28.K28Z042.datum648.translatedRoot Elkies28.K28Z042.datum649.translatedRoot
    Elkies28.K28Z042.datum647.exponent Elkies28.K28Z042.datum648.exponent Elkies28.K28Z042.datum649.exponent
    Elkies28.K28Z042.datum647.root Elkies28.K28Z042.datum648.root Elkies28.K28Z042.datum649.root
    90064 90065 90066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum647 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum647 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum647 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum648 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum648 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum648 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum649 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum649 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum649 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148686) =
      [(90064, 2), (90065, 2), (90066, 2)])

/-- Fully split scalar CSR row 148687, above 1161529. -/
theorem row_148687 : ordinaryPi (FullData.A.row (148687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161529) := ⟨Elkies28.K28Z042.datum650.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148687 : Fin 149155) 1161529
    Elkies28.K28Z042.datum650.translatedRoot Elkies28.K28Z042.datum651.translatedRoot Elkies28.K28Z042.datum652.translatedRoot
    Elkies28.K28Z042.datum650.exponent Elkies28.K28Z042.datum651.exponent Elkies28.K28Z042.datum652.exponent
    Elkies28.K28Z042.datum650.root Elkies28.K28Z042.datum651.root Elkies28.K28Z042.datum652.root
    90067 90068 90069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum650 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum650 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum650 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum651 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum651 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum651 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum652 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum652 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum652 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148687) =
      [(90067, 2), (90068, 2), (90069, 2)])

/-- Fully split scalar CSR row 148688, above 1161581. -/
theorem row_148688 : ordinaryPi (FullData.A.row (148688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161581) := ⟨Elkies28.K28Z042.datum656.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148688 : Fin 149155) 1161581
    Elkies28.K28Z042.datum656.translatedRoot Elkies28.K28Z042.datum657.translatedRoot Elkies28.K28Z042.datum658.translatedRoot
    Elkies28.K28Z042.datum656.exponent Elkies28.K28Z042.datum657.exponent Elkies28.K28Z042.datum658.exponent
    Elkies28.K28Z042.datum656.root Elkies28.K28Z042.datum657.root Elkies28.K28Z042.datum658.root
    90073 90074 90075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum656 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum656 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum656 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum657 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum657 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum657 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum658 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum658 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum658 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148688) =
      [(90073, 2), (90074, 2), (90075, 2)])

/-- Fully split scalar CSR row 148689, above 1161659. -/
theorem row_148689 : ordinaryPi (FullData.A.row (148689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161659) := ⟨Elkies28.K28Z042.datum661.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148689 : Fin 149155) 1161659
    Elkies28.K28Z042.datum661.translatedRoot Elkies28.K28Z042.datum662.translatedRoot Elkies28.K28Z042.datum663.translatedRoot
    Elkies28.K28Z042.datum661.exponent Elkies28.K28Z042.datum662.exponent Elkies28.K28Z042.datum663.exponent
    Elkies28.K28Z042.datum661.root Elkies28.K28Z042.datum662.root Elkies28.K28Z042.datum663.root
    90078 90079 90080
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum661 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum661 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum661 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum662 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum662 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum662 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum663 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum663 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum663 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90080, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148689) =
      [(90078, 2), (90079, 2), (90080, 2)])

/-- Fully split scalar CSR row 148690, above 1161749. -/
theorem row_148690 : ordinaryPi (FullData.A.row (148690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161749) := ⟨Elkies28.K28Z042.datum666.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148690 : Fin 149155) 1161749
    Elkies28.K28Z042.datum666.translatedRoot Elkies28.K28Z042.datum667.translatedRoot Elkies28.K28Z042.datum668.translatedRoot
    Elkies28.K28Z042.datum666.exponent Elkies28.K28Z042.datum667.exponent Elkies28.K28Z042.datum668.exponent
    Elkies28.K28Z042.datum666.root Elkies28.K28Z042.datum667.root Elkies28.K28Z042.datum668.root
    90083 90084 90085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum666 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum666 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum666 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum667 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum667 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum667 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum668 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum668 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum668 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148690) =
      [(90083, 2), (90084, 2), (90085, 2)])

/-- Fully split scalar CSR row 148691, above 1161851. -/
theorem row_148691 : ordinaryPi (FullData.A.row (148691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161851) := ⟨Elkies28.K28Z042.datum676.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148691 : Fin 149155) 1161851
    Elkies28.K28Z042.datum676.translatedRoot Elkies28.K28Z042.datum677.translatedRoot Elkies28.K28Z042.datum678.translatedRoot
    Elkies28.K28Z042.datum676.exponent Elkies28.K28Z042.datum677.exponent Elkies28.K28Z042.datum678.exponent
    Elkies28.K28Z042.datum676.root Elkies28.K28Z042.datum677.root Elkies28.K28Z042.datum678.root
    90093 90094 90095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum676 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum676 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum676 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum677 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum677 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum677 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum678 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum678 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum678 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148691) =
      [(90093, 2), (90094, 2), (90095, 2)])

/-- Fully split scalar CSR row 148692, above 1161883. -/
theorem row_148692 : ordinaryPi (FullData.A.row (148692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161883) := ⟨Elkies28.K28Z042.datum681.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148692 : Fin 149155) 1161883
    Elkies28.K28Z042.datum681.translatedRoot Elkies28.K28Z042.datum682.translatedRoot Elkies28.K28Z042.datum683.translatedRoot
    Elkies28.K28Z042.datum681.exponent Elkies28.K28Z042.datum682.exponent Elkies28.K28Z042.datum683.exponent
    Elkies28.K28Z042.datum681.root Elkies28.K28Z042.datum682.root Elkies28.K28Z042.datum683.root
    90098 90099 90100
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum681 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum681 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum681 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum682 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum682 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum682 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum683 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum683 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum683 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90100, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148692) =
      [(90098, 2), (90099, 2), (90100, 2)])

/-- Fully split scalar CSR row 148693, above 1161949. -/
theorem row_148693 : ordinaryPi (FullData.A.row (148693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1161949) := ⟨Elkies28.K28Z042.datum685.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148693 : Fin 149155) 1161949
    Elkies28.K28Z042.datum685.translatedRoot Elkies28.K28Z042.datum686.translatedRoot Elkies28.K28Z042.datum687.translatedRoot
    Elkies28.K28Z042.datum685.exponent Elkies28.K28Z042.datum686.exponent Elkies28.K28Z042.datum687.exponent
    Elkies28.K28Z042.datum685.root Elkies28.K28Z042.datum686.root Elkies28.K28Z042.datum687.root
    90102 90103 90104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum685 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum685 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum685 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum686 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum686 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum686 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum687 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum687 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum687 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148693) =
      [(90102, 2), (90103, 2), (90104, 2)])

/-- Fully split scalar CSR row 148694, above 1162453. -/
theorem row_148694 : ordinaryPi (FullData.A.row (148694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1162453) := ⟨Elkies28.K28Z042.datum703.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148694 : Fin 149155) 1162453
    Elkies28.K28Z042.datum703.translatedRoot Elkies28.K28Z042.datum704.translatedRoot Elkies28.K28Z042.datum705.translatedRoot
    Elkies28.K28Z042.datum703.exponent Elkies28.K28Z042.datum704.exponent Elkies28.K28Z042.datum705.exponent
    Elkies28.K28Z042.datum703.root Elkies28.K28Z042.datum704.root Elkies28.K28Z042.datum705.root
    90120 90121 90122
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum703 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum703 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum703 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum704 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum704 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum704 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum705 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum705 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum705 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90122, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148694) =
      [(90120, 2), (90121, 2), (90122, 2)])

/-- Fully split scalar CSR row 148695, above 1162493. -/
theorem row_148695 : ordinaryPi (FullData.A.row (148695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1162493) := ⟨Elkies28.K28Z042.datum708.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148695 : Fin 149155) 1162493
    Elkies28.K28Z042.datum708.translatedRoot Elkies28.K28Z042.datum709.translatedRoot Elkies28.K28Z042.datum710.translatedRoot
    Elkies28.K28Z042.datum708.exponent Elkies28.K28Z042.datum709.exponent Elkies28.K28Z042.datum710.exponent
    Elkies28.K28Z042.datum708.root Elkies28.K28Z042.datum709.root Elkies28.K28Z042.datum710.root
    90125 90126 90127
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum708 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum708 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum708 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum709 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum709 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum709 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum710 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum710 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum710 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90127, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148695) =
      [(90125, 2), (90126, 2), (90127, 2)])

/-- Fully split scalar CSR row 148696, above 1162729. -/
theorem row_148696 : ordinaryPi (FullData.A.row (148696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1162729) := ⟨Elkies28.K28Z042.datum724.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148696 : Fin 149155) 1162729
    Elkies28.K28Z042.datum724.translatedRoot Elkies28.K28Z042.datum725.translatedRoot Elkies28.K28Z042.datum726.translatedRoot
    Elkies28.K28Z042.datum724.exponent Elkies28.K28Z042.datum725.exponent Elkies28.K28Z042.datum726.exponent
    Elkies28.K28Z042.datum724.root Elkies28.K28Z042.datum725.root Elkies28.K28Z042.datum726.root
    90141 90142 90143
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum724 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum724 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum724 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum725 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum725 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum725 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum726 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum726 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum726 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90143, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148696) =
      [(90141, 2), (90142, 2), (90143, 2)])

/-- Fully split scalar CSR row 148697, above 1162753. -/
theorem row_148697 : ordinaryPi (FullData.A.row (148697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1162753) := ⟨Elkies28.K28Z042.datum729.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148697 : Fin 149155) 1162753
    Elkies28.K28Z042.datum729.translatedRoot Elkies28.K28Z042.datum730.translatedRoot Elkies28.K28Z042.datum731.translatedRoot
    Elkies28.K28Z042.datum729.exponent Elkies28.K28Z042.datum730.exponent Elkies28.K28Z042.datum731.exponent
    Elkies28.K28Z042.datum729.root Elkies28.K28Z042.datum730.root Elkies28.K28Z042.datum731.root
    90146 90147 90148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum729 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum729 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum729 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum730 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum730 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum730 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum731 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum731 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum731 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148697) =
      [(90146, 2), (90147, 2), (90148, 2)])

/-- Fully split scalar CSR row 148698, above 1162853. -/
theorem row_148698 : ordinaryPi (FullData.A.row (148698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1162853) := ⟨Elkies28.K28Z042.datum736.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148698 : Fin 149155) 1162853
    Elkies28.K28Z042.datum736.translatedRoot Elkies28.K28Z042.datum737.translatedRoot Elkies28.K28Z042.datum738.translatedRoot
    Elkies28.K28Z042.datum736.exponent Elkies28.K28Z042.datum737.exponent Elkies28.K28Z042.datum738.exponent
    Elkies28.K28Z042.datum736.root Elkies28.K28Z042.datum737.root Elkies28.K28Z042.datum738.root
    90153 90154 90155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum736 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum736 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum736 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum737 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum737 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum737 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum738 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum738 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum738 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148698) =
      [(90153, 2), (90154, 2), (90155, 2)])

/-- Fully split scalar CSR row 148699, above 1162877. -/
theorem row_148699 : ordinaryPi (FullData.A.row (148699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1162877) := ⟨Elkies28.K28Z042.datum741.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148699 : Fin 149155) 1162877
    Elkies28.K28Z042.datum741.translatedRoot Elkies28.K28Z042.datum742.translatedRoot Elkies28.K28Z042.datum743.translatedRoot
    Elkies28.K28Z042.datum741.exponent Elkies28.K28Z042.datum742.exponent Elkies28.K28Z042.datum743.exponent
    Elkies28.K28Z042.datum741.root Elkies28.K28Z042.datum742.root Elkies28.K28Z042.datum743.root
    90158 90159 90160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum741 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum741 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum741 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum742 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum742 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum742 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum743 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum743 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum743 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148699) =
      [(90158, 2), (90159, 2), (90160, 2)])

/-- Fully split scalar CSR row 148700, above 1162937. -/
theorem row_148700 : ordinaryPi (FullData.A.row (148700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1162937) := ⟨Elkies28.K28Z042.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148700 : Fin 149155) 1162937
    Elkies28.K28Z042.datum746.translatedRoot Elkies28.K28Z042.datum747.translatedRoot Elkies28.K28Z042.datum748.translatedRoot
    Elkies28.K28Z042.datum746.exponent Elkies28.K28Z042.datum747.exponent Elkies28.K28Z042.datum748.exponent
    Elkies28.K28Z042.datum746.root Elkies28.K28Z042.datum747.root Elkies28.K28Z042.datum748.root
    90163 90164 90165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum746 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum746 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum746 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum747 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum747 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum747 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum748 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum748 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum748 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148700) =
      [(90163, 2), (90164, 2), (90165, 2)])

/-- Fully split scalar CSR row 148701, above 1162991. -/
theorem row_148701 : ordinaryPi (FullData.A.row (148701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1162991) := ⟨Elkies28.K28Z042.datum752.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148701 : Fin 149155) 1162991
    Elkies28.K28Z042.datum752.translatedRoot Elkies28.K28Z042.datum753.translatedRoot Elkies28.K28Z042.datum754.translatedRoot
    Elkies28.K28Z042.datum752.exponent Elkies28.K28Z042.datum753.exponent Elkies28.K28Z042.datum754.exponent
    Elkies28.K28Z042.datum752.root Elkies28.K28Z042.datum753.root Elkies28.K28Z042.datum754.root
    90169 90170 90171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum752 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum752 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum752 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum753 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum753 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum753 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum754 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum754 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum754 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148701) =
      [(90169, 2), (90170, 2), (90171, 2)])

/-- Fully split scalar CSR row 148702, above 1163011. -/
theorem row_148702 : ordinaryPi (FullData.A.row (148702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1163011) := ⟨Elkies28.K28Z042.datum755.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148702 : Fin 149155) 1163011
    Elkies28.K28Z042.datum755.translatedRoot Elkies28.K28Z042.datum756.translatedRoot Elkies28.K28Z042.datum757.translatedRoot
    Elkies28.K28Z042.datum755.exponent Elkies28.K28Z042.datum756.exponent Elkies28.K28Z042.datum757.exponent
    Elkies28.K28Z042.datum755.root Elkies28.K28Z042.datum756.root Elkies28.K28Z042.datum757.root
    90172 90173 90174
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum755 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum755 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum755 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum756 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum756 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum756 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum757 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum757 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum757 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90174, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148702) =
      [(90172, 2), (90173, 2), (90174, 2)])

/-- Fully split scalar CSR row 148703, above 1163131. -/
theorem row_148703 : ordinaryPi (FullData.A.row (148703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1163131) := ⟨Elkies28.K28Z042.datum764.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148703 : Fin 149155) 1163131
    Elkies28.K28Z042.datum764.translatedRoot Elkies28.K28Z042.datum765.translatedRoot Elkies28.K28Z042.datum766.translatedRoot
    Elkies28.K28Z042.datum764.exponent Elkies28.K28Z042.datum765.exponent Elkies28.K28Z042.datum766.exponent
    Elkies28.K28Z042.datum764.root Elkies28.K28Z042.datum765.root Elkies28.K28Z042.datum766.root
    90181 90182 90183
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum764 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum764 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum764 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum765 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum765 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum765 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum766 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum766 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum766 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90183, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148703) =
      [(90181, 2), (90182, 2), (90183, 2)])

/-- Fully split scalar CSR row 148704, above 1163143. -/
theorem row_148704 : ordinaryPi (FullData.A.row (148704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1163143) := ⟨Elkies28.K28Z042.datum768.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148704 : Fin 149155) 1163143
    Elkies28.K28Z042.datum768.translatedRoot Elkies28.K28Z042.datum769.translatedRoot Elkies28.K28Z042.datum770.translatedRoot
    Elkies28.K28Z042.datum768.exponent Elkies28.K28Z042.datum769.exponent Elkies28.K28Z042.datum770.exponent
    Elkies28.K28Z042.datum768.root Elkies28.K28Z042.datum769.root Elkies28.K28Z042.datum770.root
    90185 90186 90187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum768 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum768 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum768 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum769 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum769 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum769 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum770 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum770 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum770 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148704) =
      [(90185, 2), (90186, 2), (90187, 2)])

/-- Fully split scalar CSR row 148705, above 1163177. -/
theorem row_148705 : ordinaryPi (FullData.A.row (148705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1163177) := ⟨Elkies28.K28Z042.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148705 : Fin 149155) 1163177
    Elkies28.K28Z042.datum773.translatedRoot Elkies28.K28Z042.datum774.translatedRoot Elkies28.K28Z042.datum775.translatedRoot
    Elkies28.K28Z042.datum773.exponent Elkies28.K28Z042.datum774.exponent Elkies28.K28Z042.datum775.exponent
    Elkies28.K28Z042.datum773.root Elkies28.K28Z042.datum774.root Elkies28.K28Z042.datum775.root
    90190 90191 90192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum773 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum773 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum773 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum774 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum774 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum774 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum775 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum775 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum775 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148705) =
      [(90190, 2), (90191, 2), (90192, 2)])

/-- Fully split scalar CSR row 148706, above 1163311. -/
theorem row_148706 : ordinaryPi (FullData.A.row (148706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1163311) := ⟨Elkies28.K28Z042.datum781.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148706 : Fin 149155) 1163311
    Elkies28.K28Z042.datum781.translatedRoot Elkies28.K28Z042.datum782.translatedRoot Elkies28.K28Z042.datum783.translatedRoot
    Elkies28.K28Z042.datum781.exponent Elkies28.K28Z042.datum782.exponent Elkies28.K28Z042.datum783.exponent
    Elkies28.K28Z042.datum781.root Elkies28.K28Z042.datum782.root Elkies28.K28Z042.datum783.root
    90198 90199 90200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum781 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum781 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum781 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum782 ∈ Elkies28.K28C450.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum782 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum782 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum783 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum783 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum783 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148706) =
      [(90198, 2), (90199, 2), (90200, 2)])

/-- Fully split scalar CSR row 148707, above 1163423. -/
theorem row_148707 : ordinaryPi (FullData.A.row (148707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1163423) := ⟨Elkies28.K28Z042.datum787.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148707 : Fin 149155) 1163423
    Elkies28.K28Z042.datum787.translatedRoot Elkies28.K28Z042.datum788.translatedRoot Elkies28.K28Z042.datum789.translatedRoot
    Elkies28.K28Z042.datum787.exponent Elkies28.K28Z042.datum788.exponent Elkies28.K28Z042.datum789.exponent
    Elkies28.K28Z042.datum787.root Elkies28.K28Z042.datum788.root Elkies28.K28Z042.datum789.root
    90204 90205 90206
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum787 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum787 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum787 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum788 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum788 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum788 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum789 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum789 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum789 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90206, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148707) =
      [(90204, 2), (90205, 2), (90206, 2)])

/-- Fully split scalar CSR row 148708, above 1163441. -/
theorem row_148708 : ordinaryPi (FullData.A.row (148708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1163441) := ⟨Elkies28.K28Z042.datum791.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148708 : Fin 149155) 1163441
    Elkies28.K28Z042.datum791.translatedRoot Elkies28.K28Z042.datum792.translatedRoot Elkies28.K28Z042.datum793.translatedRoot
    Elkies28.K28Z042.datum791.exponent Elkies28.K28Z042.datum792.exponent Elkies28.K28Z042.datum793.exponent
    Elkies28.K28Z042.datum791.root Elkies28.K28Z042.datum792.root Elkies28.K28Z042.datum793.root
    90208 90209 90210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum791 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum791 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum791 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum792 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum792 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum792 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum793 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum793 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum793 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148708) =
      [(90208, 2), (90209, 2), (90210, 2)])

/-- Fully split scalar CSR row 148709, above 1163467. -/
theorem row_148709 : ordinaryPi (FullData.A.row (148709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1163467) := ⟨Elkies28.K28Z042.datum794.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148709 : Fin 149155) 1163467
    Elkies28.K28Z042.datum794.translatedRoot Elkies28.K28Z042.datum795.translatedRoot Elkies28.K28Z042.datum796.translatedRoot
    Elkies28.K28Z042.datum794.exponent Elkies28.K28Z042.datum795.exponent Elkies28.K28Z042.datum796.exponent
    Elkies28.K28Z042.datum794.root Elkies28.K28Z042.datum795.root Elkies28.K28Z042.datum796.root
    90211 90212 90213
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum794 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum794 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum794 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum795 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum795 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum795 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum796 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum796 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum796 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90213, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148709) =
      [(90211, 2), (90212, 2), (90213, 2)])

/-- Fully split scalar CSR row 148710, above 1163543. -/
theorem row_148710 : ordinaryPi (FullData.A.row (148710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1163543) := ⟨Elkies28.K28Z042.datum800.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148710 : Fin 149155) 1163543
    Elkies28.K28Z042.datum800.translatedRoot Elkies28.K28Z042.datum801.translatedRoot Elkies28.K28Z042.datum802.translatedRoot
    Elkies28.K28Z042.datum800.exponent Elkies28.K28Z042.datum801.exponent Elkies28.K28Z042.datum802.exponent
    Elkies28.K28Z042.datum800.root Elkies28.K28Z042.datum801.root Elkies28.K28Z042.datum802.root
    90217 90218 90219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum800 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum800 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum800 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum801 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum801 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum801 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum802 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum802 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum802 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148710) =
      [(90217, 2), (90218, 2), (90219, 2)])

/-- Fully split scalar CSR row 148711, above 1163753. -/
theorem row_148711 : ordinaryPi (FullData.A.row (148711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1163753) := ⟨Elkies28.K28Z042.datum813.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148711 : Fin 149155) 1163753
    Elkies28.K28Z042.datum813.translatedRoot Elkies28.K28Z042.datum814.translatedRoot Elkies28.K28Z042.datum815.translatedRoot
    Elkies28.K28Z042.datum813.exponent Elkies28.K28Z042.datum814.exponent Elkies28.K28Z042.datum815.exponent
    Elkies28.K28Z042.datum813.root Elkies28.K28Z042.datum814.root Elkies28.K28Z042.datum815.root
    90230 90231 90232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum813 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum813 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum813 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum814 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum814 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum814 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum815 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum815 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum815 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148711) =
      [(90230, 2), (90231, 2), (90232, 2)])

/-- Fully split scalar CSR row 148712, above 1163783. -/
theorem row_148712 : ordinaryPi (FullData.A.row (148712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1163783) := ⟨Elkies28.K28Z042.datum817.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148712 : Fin 149155) 1163783
    Elkies28.K28Z042.datum817.translatedRoot Elkies28.K28Z042.datum818.translatedRoot Elkies28.K28Z042.datum819.translatedRoot
    Elkies28.K28Z042.datum817.exponent Elkies28.K28Z042.datum818.exponent Elkies28.K28Z042.datum819.exponent
    Elkies28.K28Z042.datum817.root Elkies28.K28Z042.datum818.root Elkies28.K28Z042.datum819.root
    90234 90235 90236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum817 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum817 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum817 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum818 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum818 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum818 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum819 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum819 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum819 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148712) =
      [(90234, 2), (90235, 2), (90236, 2)])

/-- Fully split scalar CSR row 148713, above 1163891. -/
theorem row_148713 : ordinaryPi (FullData.A.row (148713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1163891) := ⟨Elkies28.K28Z042.datum823.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148713 : Fin 149155) 1163891
    Elkies28.K28Z042.datum823.translatedRoot Elkies28.K28Z042.datum824.translatedRoot Elkies28.K28Z042.datum825.translatedRoot
    Elkies28.K28Z042.datum823.exponent Elkies28.K28Z042.datum824.exponent Elkies28.K28Z042.datum825.exponent
    Elkies28.K28Z042.datum823.root Elkies28.K28Z042.datum824.root Elkies28.K28Z042.datum825.root
    90240 90241 90242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum823 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum823 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum823 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum824 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum824 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum824 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum825 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum825 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum825 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148713) =
      [(90240, 2), (90241, 2), (90242, 2)])

/-- Fully split scalar CSR row 148714, above 1164181. -/
theorem row_148714 : ordinaryPi (FullData.A.row (148714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1164181) := ⟨Elkies28.K28Z042.datum838.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148714 : Fin 149155) 1164181
    Elkies28.K28Z042.datum838.translatedRoot Elkies28.K28Z042.datum839.translatedRoot Elkies28.K28Z042.datum840.translatedRoot
    Elkies28.K28Z042.datum838.exponent Elkies28.K28Z042.datum839.exponent Elkies28.K28Z042.datum840.exponent
    Elkies28.K28Z042.datum838.root Elkies28.K28Z042.datum839.root Elkies28.K28Z042.datum840.root
    90255 90256 90257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum838 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum838 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum838 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum839 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum839 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum839 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum840 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum840 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum840 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148714) =
      [(90255, 2), (90256, 2), (90257, 2)])

/-- Fully split scalar CSR row 148715, above 1164343. -/
theorem row_148715 : ordinaryPi (FullData.A.row (148715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1164343) := ⟨Elkies28.K28Z042.datum843.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148715 : Fin 149155) 1164343
    Elkies28.K28Z042.datum843.translatedRoot Elkies28.K28Z042.datum844.translatedRoot Elkies28.K28Z042.datum845.translatedRoot
    Elkies28.K28Z042.datum843.exponent Elkies28.K28Z042.datum844.exponent Elkies28.K28Z042.datum845.exponent
    Elkies28.K28Z042.datum843.root Elkies28.K28Z042.datum844.root Elkies28.K28Z042.datum845.root
    90260 90261 90262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum843 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum843 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum843 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum844 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum844 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum844 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum845 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum845 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum845 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148715) =
      [(90260, 2), (90261, 2), (90262, 2)])

/-- Fully split scalar CSR row 148716, above 1164419. -/
theorem row_148716 : ordinaryPi (FullData.A.row (148716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1164419) := ⟨Elkies28.K28Z042.datum847.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148716 : Fin 149155) 1164419
    Elkies28.K28Z042.datum847.translatedRoot Elkies28.K28Z042.datum848.translatedRoot Elkies28.K28Z042.datum849.translatedRoot
    Elkies28.K28Z042.datum847.exponent Elkies28.K28Z042.datum848.exponent Elkies28.K28Z042.datum849.exponent
    Elkies28.K28Z042.datum847.root Elkies28.K28Z042.datum848.root Elkies28.K28Z042.datum849.root
    90264 90265 90266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum847 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum847 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum847 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum848 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum848 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum848 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum849 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum849 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum849 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148716) =
      [(90264, 2), (90265, 2), (90266, 2)])

/-- Fully split scalar CSR row 148717, above 1164571. -/
theorem row_148717 : ordinaryPi (FullData.A.row (148717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1164571) := ⟨Elkies28.K28Z042.datum857.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148717 : Fin 149155) 1164571
    Elkies28.K28Z042.datum857.translatedRoot Elkies28.K28Z042.datum858.translatedRoot Elkies28.K28Z042.datum859.translatedRoot
    Elkies28.K28Z042.datum857.exponent Elkies28.K28Z042.datum858.exponent Elkies28.K28Z042.datum859.exponent
    Elkies28.K28Z042.datum857.root Elkies28.K28Z042.datum858.root Elkies28.K28Z042.datum859.root
    90274 90275 90276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum857 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum857 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum857 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum858 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum858 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum858 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum859 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum859 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum859 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148717) =
      [(90274, 2), (90275, 2), (90276, 2)])

/-- Fully split scalar CSR row 148718, above 1164587. -/
theorem row_148718 : ordinaryPi (FullData.A.row (148718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1164587) := ⟨Elkies28.K28Z042.datum860.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148718 : Fin 149155) 1164587
    Elkies28.K28Z042.datum860.translatedRoot Elkies28.K28Z042.datum861.translatedRoot Elkies28.K28Z042.datum862.translatedRoot
    Elkies28.K28Z042.datum860.exponent Elkies28.K28Z042.datum861.exponent Elkies28.K28Z042.datum862.exponent
    Elkies28.K28Z042.datum860.root Elkies28.K28Z042.datum861.root Elkies28.K28Z042.datum862.root
    90277 90278 90279
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum860 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum860 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum860 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum861 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum861 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum861 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum862 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum862 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum862 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90279, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148718) =
      [(90277, 2), (90278, 2), (90279, 2)])

/-- Fully split scalar CSR row 148719, above 1164607. -/
theorem row_148719 : ordinaryPi (FullData.A.row (148719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1164607) := ⟨Elkies28.K28Z042.datum865.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148719 : Fin 149155) 1164607
    Elkies28.K28Z042.datum865.translatedRoot Elkies28.K28Z042.datum866.translatedRoot Elkies28.K28Z042.datum867.translatedRoot
    Elkies28.K28Z042.datum865.exponent Elkies28.K28Z042.datum866.exponent Elkies28.K28Z042.datum867.exponent
    Elkies28.K28Z042.datum865.root Elkies28.K28Z042.datum866.root Elkies28.K28Z042.datum867.root
    90282 90283 90284
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum865 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum865 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum865 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum866 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum866 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum866 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum867 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum867 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum867 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90284, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148719) =
      [(90282, 2), (90283, 2), (90284, 2)])

/-- Fully split scalar CSR row 148720, above 1164689. -/
theorem row_148720 : ordinaryPi (FullData.A.row (148720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1164689) := ⟨Elkies28.K28Z042.datum872.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148720 : Fin 149155) 1164689
    Elkies28.K28Z042.datum872.translatedRoot Elkies28.K28Z042.datum873.translatedRoot Elkies28.K28Z042.datum874.translatedRoot
    Elkies28.K28Z042.datum872.exponent Elkies28.K28Z042.datum873.exponent Elkies28.K28Z042.datum874.exponent
    Elkies28.K28Z042.datum872.root Elkies28.K28Z042.datum873.root Elkies28.K28Z042.datum874.root
    90289 90290 90291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum872 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum872 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum872 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum873 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum873 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum873 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum874 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum874 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum874 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148720) =
      [(90289, 2), (90290, 2), (90291, 2)])

/-- Fully split scalar CSR row 148721, above 1164899. -/
theorem row_148721 : ordinaryPi (FullData.A.row (148721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1164899) := ⟨Elkies28.K28Z042.datum884.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148721 : Fin 149155) 1164899
    Elkies28.K28Z042.datum884.translatedRoot Elkies28.K28Z042.datum885.translatedRoot Elkies28.K28Z042.datum886.translatedRoot
    Elkies28.K28Z042.datum884.exponent Elkies28.K28Z042.datum885.exponent Elkies28.K28Z042.datum886.exponent
    Elkies28.K28Z042.datum884.root Elkies28.K28Z042.datum885.root Elkies28.K28Z042.datum886.root
    90301 90302 90303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum884 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum884 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum884 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum885 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum885 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum885 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum886 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum886 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum886 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148721) =
      [(90301, 2), (90302, 2), (90303, 2)])

/-- Fully split scalar CSR row 148722, above 1164937. -/
theorem row_148722 : ordinaryPi (FullData.A.row (148722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1164937) := ⟨Elkies28.K28Z042.datum887.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148722 : Fin 149155) 1164937
    Elkies28.K28Z042.datum887.translatedRoot Elkies28.K28Z042.datum888.translatedRoot Elkies28.K28Z042.datum889.translatedRoot
    Elkies28.K28Z042.datum887.exponent Elkies28.K28Z042.datum888.exponent Elkies28.K28Z042.datum889.exponent
    Elkies28.K28Z042.datum887.root Elkies28.K28Z042.datum888.root Elkies28.K28Z042.datum889.root
    90304 90305 90306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum887 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum887 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum887 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum888 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum888 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum888 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum889 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum889 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum889 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148722) =
      [(90304, 2), (90305, 2), (90306, 2)])

/-- Fully split scalar CSR row 148723, above 1165069. -/
theorem row_148723 : ordinaryPi (FullData.A.row (148723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165069) := ⟨Elkies28.K28Z042.datum896.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148723 : Fin 149155) 1165069
    Elkies28.K28Z042.datum896.translatedRoot Elkies28.K28Z042.datum897.translatedRoot Elkies28.K28Z042.datum898.translatedRoot
    Elkies28.K28Z042.datum896.exponent Elkies28.K28Z042.datum897.exponent Elkies28.K28Z042.datum898.exponent
    Elkies28.K28Z042.datum896.root Elkies28.K28Z042.datum897.root Elkies28.K28Z042.datum898.root
    90313 90314 90315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum896 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum896 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum896 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum897 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum897 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum897 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum898 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum898 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum898 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148723) =
      [(90313, 2), (90314, 2), (90315, 2)])

/-- Fully split scalar CSR row 148724, above 1165079. -/
theorem row_148724 : ordinaryPi (FullData.A.row (148724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165079) := ⟨Elkies28.K28Z042.datum899.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148724 : Fin 149155) 1165079
    Elkies28.K28Z042.datum899.translatedRoot Elkies28.K28Z042.datum900.translatedRoot Elkies28.K28Z042.datum901.translatedRoot
    Elkies28.K28Z042.datum899.exponent Elkies28.K28Z042.datum900.exponent Elkies28.K28Z042.datum901.exponent
    Elkies28.K28Z042.datum899.root Elkies28.K28Z042.datum900.root Elkies28.K28Z042.datum901.root
    90316 90317 90318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum899 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum899 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum899 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum900 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum900 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum900 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum901 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum901 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum901 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148724) =
      [(90316, 2), (90317, 2), (90318, 2)])

/-- Fully split scalar CSR row 148725, above 1165121. -/
theorem row_148725 : ordinaryPi (FullData.A.row (148725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165121) := ⟨Elkies28.K28Z042.datum903.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148725 : Fin 149155) 1165121
    Elkies28.K28Z042.datum903.translatedRoot Elkies28.K28Z042.datum904.translatedRoot Elkies28.K28Z042.datum905.translatedRoot
    Elkies28.K28Z042.datum903.exponent Elkies28.K28Z042.datum904.exponent Elkies28.K28Z042.datum905.exponent
    Elkies28.K28Z042.datum903.root Elkies28.K28Z042.datum904.root Elkies28.K28Z042.datum905.root
    90320 90321 90322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum903 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum903 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum903 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum904 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum904 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum904 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum905 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum905 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum905 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148725) =
      [(90320, 2), (90321, 2), (90322, 2)])

/-- Fully split scalar CSR row 148726, above 1165139. -/
theorem row_148726 : ordinaryPi (FullData.A.row (148726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165139) := ⟨Elkies28.K28Z042.datum907.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148726 : Fin 149155) 1165139
    Elkies28.K28Z042.datum907.translatedRoot Elkies28.K28Z042.datum908.translatedRoot Elkies28.K28Z042.datum909.translatedRoot
    Elkies28.K28Z042.datum907.exponent Elkies28.K28Z042.datum908.exponent Elkies28.K28Z042.datum909.exponent
    Elkies28.K28Z042.datum907.root Elkies28.K28Z042.datum908.root Elkies28.K28Z042.datum909.root
    90324 90325 90326
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum907 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum907 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum907 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum908 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum908 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum908 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum909 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum909 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum909 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90326, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148726) =
      [(90324, 2), (90325, 2), (90326, 2)])

/-- Fully split scalar CSR row 148727, above 1165183. -/
theorem row_148727 : ordinaryPi (FullData.A.row (148727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165183) := ⟨Elkies28.K28Z042.datum911.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148727 : Fin 149155) 1165183
    Elkies28.K28Z042.datum911.translatedRoot Elkies28.K28Z042.datum912.translatedRoot Elkies28.K28Z042.datum913.translatedRoot
    Elkies28.K28Z042.datum911.exponent Elkies28.K28Z042.datum912.exponent Elkies28.K28Z042.datum913.exponent
    Elkies28.K28Z042.datum911.root Elkies28.K28Z042.datum912.root Elkies28.K28Z042.datum913.root
    90328 90329 90330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum911 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum911 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum911 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum912 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum912 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum912 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum913 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum913 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum913 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148727) =
      [(90328, 2), (90329, 2), (90330, 2)])

/-- Fully split scalar CSR row 148728, above 1165189. -/
theorem row_148728 : ordinaryPi (FullData.A.row (148728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165189) := ⟨Elkies28.K28Z042.datum914.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148728 : Fin 149155) 1165189
    Elkies28.K28Z042.datum914.translatedRoot Elkies28.K28Z042.datum915.translatedRoot Elkies28.K28Z042.datum916.translatedRoot
    Elkies28.K28Z042.datum914.exponent Elkies28.K28Z042.datum915.exponent Elkies28.K28Z042.datum916.exponent
    Elkies28.K28Z042.datum914.root Elkies28.K28Z042.datum915.root Elkies28.K28Z042.datum916.root
    90331 90332 90333
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum914 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum914 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum914 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum915 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum915 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum915 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum916 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum916 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum916 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90333, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148728) =
      [(90331, 2), (90332, 2), (90333, 2)])

/-- Fully split scalar CSR row 148729, above 1165201. -/
theorem row_148729 : ordinaryPi (FullData.A.row (148729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165201) := ⟨Elkies28.K28Z042.datum918.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148729 : Fin 149155) 1165201
    Elkies28.K28Z042.datum918.translatedRoot Elkies28.K28Z042.datum919.translatedRoot Elkies28.K28Z042.datum920.translatedRoot
    Elkies28.K28Z042.datum918.exponent Elkies28.K28Z042.datum919.exponent Elkies28.K28Z042.datum920.exponent
    Elkies28.K28Z042.datum918.root Elkies28.K28Z042.datum919.root Elkies28.K28Z042.datum920.root
    90335 90336 90337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum918 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum918 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum918 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum919 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum919 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum919 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum920 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum920 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum920 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148729) =
      [(90335, 2), (90336, 2), (90337, 2)])

/-- Fully split scalar CSR row 148730, above 1165217. -/
theorem row_148730 : ordinaryPi (FullData.A.row (148730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165217) := ⟨Elkies28.K28Z042.datum922.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148730 : Fin 149155) 1165217
    Elkies28.K28Z042.datum922.translatedRoot Elkies28.K28Z042.datum923.translatedRoot Elkies28.K28Z042.datum924.translatedRoot
    Elkies28.K28Z042.datum922.exponent Elkies28.K28Z042.datum923.exponent Elkies28.K28Z042.datum924.exponent
    Elkies28.K28Z042.datum922.root Elkies28.K28Z042.datum923.root Elkies28.K28Z042.datum924.root
    90339 90340 90341
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum922 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum922 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum922 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum923 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum923 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum923 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum924 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum924 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum924 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90341, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148730) =
      [(90339, 2), (90340, 2), (90341, 2)])

/-- Fully split scalar CSR row 148731, above 1165357. -/
theorem row_148731 : ordinaryPi (FullData.A.row (148731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165357) := ⟨Elkies28.K28Z042.datum929.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148731 : Fin 149155) 1165357
    Elkies28.K28Z042.datum929.translatedRoot Elkies28.K28Z042.datum930.translatedRoot Elkies28.K28Z042.datum931.translatedRoot
    Elkies28.K28Z042.datum929.exponent Elkies28.K28Z042.datum930.exponent Elkies28.K28Z042.datum931.exponent
    Elkies28.K28Z042.datum929.root Elkies28.K28Z042.datum930.root Elkies28.K28Z042.datum931.root
    90346 90347 90348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum929 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum929 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum929 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum930 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum930 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum930 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum931 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum931 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum931 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148731) =
      [(90346, 2), (90347, 2), (90348, 2)])

/-- Fully split scalar CSR row 148732, above 1165583. -/
theorem row_148732 : ordinaryPi (FullData.A.row (148732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165583) := ⟨Elkies28.K28Z042.datum941.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148732 : Fin 149155) 1165583
    Elkies28.K28Z042.datum941.translatedRoot Elkies28.K28Z042.datum942.translatedRoot Elkies28.K28Z042.datum943.translatedRoot
    Elkies28.K28Z042.datum941.exponent Elkies28.K28Z042.datum942.exponent Elkies28.K28Z042.datum943.exponent
    Elkies28.K28Z042.datum941.root Elkies28.K28Z042.datum942.root Elkies28.K28Z042.datum943.root
    90358 90359 90360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum941 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum941 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum941 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum942 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum942 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum942 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum943 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum943 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum943 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148732) =
      [(90358, 2), (90359, 2), (90360, 2)])

/-- Fully split scalar CSR row 148733, above 1165691. -/
theorem row_148733 : ordinaryPi (FullData.A.row (148733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165691) := ⟨Elkies28.K28Z042.datum946.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148733 : Fin 149155) 1165691
    Elkies28.K28Z042.datum946.translatedRoot Elkies28.K28Z042.datum947.translatedRoot Elkies28.K28Z042.datum948.translatedRoot
    Elkies28.K28Z042.datum946.exponent Elkies28.K28Z042.datum947.exponent Elkies28.K28Z042.datum948.exponent
    Elkies28.K28Z042.datum946.root Elkies28.K28Z042.datum947.root Elkies28.K28Z042.datum948.root
    90363 90364 90365
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum946 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum946 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum946 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum947 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum947 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum947 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum948 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum948 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum948 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90365, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148733) =
      [(90363, 2), (90364, 2), (90365, 2)])

/-- Fully split scalar CSR row 148734, above 1165751. -/
theorem row_148734 : ordinaryPi (FullData.A.row (148734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165751) := ⟨Elkies28.K28Z042.datum952.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148734 : Fin 149155) 1165751
    Elkies28.K28Z042.datum952.translatedRoot Elkies28.K28Z042.datum953.translatedRoot Elkies28.K28Z042.datum954.translatedRoot
    Elkies28.K28Z042.datum952.exponent Elkies28.K28Z042.datum953.exponent Elkies28.K28Z042.datum954.exponent
    Elkies28.K28Z042.datum952.root Elkies28.K28Z042.datum953.root Elkies28.K28Z042.datum954.root
    90369 90370 90371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum952 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum952 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum952 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum953 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum953 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum953 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum954 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum954 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum954 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148734) =
      [(90369, 2), (90370, 2), (90371, 2)])

/-- Fully split scalar CSR row 148735, above 1165777. -/
theorem row_148735 : ordinaryPi (FullData.A.row (148735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165777) := ⟨Elkies28.K28Z042.datum955.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148735 : Fin 149155) 1165777
    Elkies28.K28Z042.datum955.translatedRoot Elkies28.K28Z042.datum956.translatedRoot Elkies28.K28Z042.datum957.translatedRoot
    Elkies28.K28Z042.datum955.exponent Elkies28.K28Z042.datum956.exponent Elkies28.K28Z042.datum957.exponent
    Elkies28.K28Z042.datum955.root Elkies28.K28Z042.datum956.root Elkies28.K28Z042.datum957.root
    90372 90373 90374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum955 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum955 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum955 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum956 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum956 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum956 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum957 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum957 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum957 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148735) =
      [(90372, 2), (90373, 2), (90374, 2)])

/-- Fully split scalar CSR row 148736, above 1165837. -/
theorem row_148736 : ordinaryPi (FullData.A.row (148736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165837) := ⟨Elkies28.K28Z042.datum961.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148736 : Fin 149155) 1165837
    Elkies28.K28Z042.datum961.translatedRoot Elkies28.K28Z042.datum962.translatedRoot Elkies28.K28Z042.datum963.translatedRoot
    Elkies28.K28Z042.datum961.exponent Elkies28.K28Z042.datum962.exponent Elkies28.K28Z042.datum963.exponent
    Elkies28.K28Z042.datum961.root Elkies28.K28Z042.datum962.root Elkies28.K28Z042.datum963.root
    90378 90379 90380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum961 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum961 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum961 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum962 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum962 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum962 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum963 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum963 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum963 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148736) =
      [(90378, 2), (90379, 2), (90380, 2)])

/-- Fully split scalar CSR row 148737, above 1165873. -/
theorem row_148737 : ordinaryPi (FullData.A.row (148737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165873) := ⟨Elkies28.K28Z042.datum966.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148737 : Fin 149155) 1165873
    Elkies28.K28Z042.datum966.translatedRoot Elkies28.K28Z042.datum967.translatedRoot Elkies28.K28Z042.datum968.translatedRoot
    Elkies28.K28Z042.datum966.exponent Elkies28.K28Z042.datum967.exponent Elkies28.K28Z042.datum968.exponent
    Elkies28.K28Z042.datum966.root Elkies28.K28Z042.datum967.root Elkies28.K28Z042.datum968.root
    90383 90384 90385
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum966 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum966 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum966 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum967 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum967 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum967 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum968 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum968 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum968 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90385, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148737) =
      [(90383, 2), (90384, 2), (90385, 2)])

/-- Fully split scalar CSR row 148738, above 1165919. -/
theorem row_148738 : ordinaryPi (FullData.A.row (148738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165919) := ⟨Elkies28.K28Z042.datum971.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148738 : Fin 149155) 1165919
    Elkies28.K28Z042.datum971.translatedRoot Elkies28.K28Z042.datum972.translatedRoot Elkies28.K28Z042.datum973.translatedRoot
    Elkies28.K28Z042.datum971.exponent Elkies28.K28Z042.datum972.exponent Elkies28.K28Z042.datum973.exponent
    Elkies28.K28Z042.datum971.root Elkies28.K28Z042.datum972.root Elkies28.K28Z042.datum973.root
    90388 90389 90390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum971 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum971 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum971 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum972 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum972 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum972 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum973 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum973 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum973 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148738) =
      [(90388, 2), (90389, 2), (90390, 2)])

/-- Fully split scalar CSR row 148739, above 1165949. -/
theorem row_148739 : ordinaryPi (FullData.A.row (148739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165949) := ⟨Elkies28.K28Z042.datum978.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148739 : Fin 149155) 1165949
    Elkies28.K28Z042.datum978.translatedRoot Elkies28.K28Z042.datum979.translatedRoot Elkies28.K28Z042.datum980.translatedRoot
    Elkies28.K28Z042.datum978.exponent Elkies28.K28Z042.datum979.exponent Elkies28.K28Z042.datum980.exponent
    Elkies28.K28Z042.datum978.root Elkies28.K28Z042.datum979.root Elkies28.K28Z042.datum980.root
    90395 90396 90397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum978 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum978 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum978 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum979 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum979 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum979 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum980 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum980 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum980 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148739) =
      [(90395, 2), (90396, 2), (90397, 2)])

/-- Fully split scalar CSR row 148740, above 1165951. -/
theorem row_148740 : ordinaryPi (FullData.A.row (148740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1165951) := ⟨Elkies28.K28Z042.datum981.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148740 : Fin 149155) 1165951
    Elkies28.K28Z042.datum981.translatedRoot Elkies28.K28Z042.datum982.translatedRoot Elkies28.K28Z042.datum983.translatedRoot
    Elkies28.K28Z042.datum981.exponent Elkies28.K28Z042.datum982.exponent Elkies28.K28Z042.datum983.exponent
    Elkies28.K28Z042.datum981.root Elkies28.K28Z042.datum982.root Elkies28.K28Z042.datum983.root
    90398 90399 90400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum981 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum981 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum981 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum982 ∈ Elkies28.K28C451.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum982 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum982 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum983 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum983 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum983 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148740) =
      [(90398, 2), (90399, 2), (90400, 2)])

/-- Fully split scalar CSR row 148741, above 1166227. -/
theorem row_148741 : ordinaryPi (FullData.A.row (148741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1166227) := ⟨Elkies28.K28Z042.datum993.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148741 : Fin 149155) 1166227
    Elkies28.K28Z042.datum993.translatedRoot Elkies28.K28Z042.datum994.translatedRoot Elkies28.K28Z042.datum995.translatedRoot
    Elkies28.K28Z042.datum993.exponent Elkies28.K28Z042.datum994.exponent Elkies28.K28Z042.datum995.exponent
    Elkies28.K28Z042.datum993.root Elkies28.K28Z042.datum994.root Elkies28.K28Z042.datum995.root
    90410 90411 90412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum993 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum993 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum993 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum994 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum994 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum994 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum995 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum995 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum995 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148741) =
      [(90410, 2), (90411, 2), (90412, 2)])

/-- Fully split scalar CSR row 148742, above 1166393. -/
theorem row_148742 : ordinaryPi (FullData.A.row (148742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1166393) := ⟨Elkies28.K28Z042.datum999.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148742 : Fin 149155) 1166393
    Elkies28.K28Z042.datum999.translatedRoot Elkies28.K28Z043.datum000.translatedRoot Elkies28.K28Z043.datum001.translatedRoot
    Elkies28.K28Z042.datum999.exponent Elkies28.K28Z043.datum000.exponent Elkies28.K28Z043.datum001.exponent
    Elkies28.K28Z042.datum999.root Elkies28.K28Z043.datum000.root Elkies28.K28Z043.datum001.root
    90416 90417 90418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum999 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum999 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum999 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum000 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum000 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum000 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum001 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum001 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum001 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148742) =
      [(90416, 2), (90417, 2), (90418, 2)])

/-- Fully split scalar CSR row 148743, above 1166413. -/
theorem row_148743 : ordinaryPi (FullData.A.row (148743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1166413) := ⟨Elkies28.K28Z043.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148743 : Fin 149155) 1166413
    Elkies28.K28Z043.datum002.translatedRoot Elkies28.K28Z043.datum003.translatedRoot Elkies28.K28Z043.datum004.translatedRoot
    Elkies28.K28Z043.datum002.exponent Elkies28.K28Z043.datum003.exponent Elkies28.K28Z043.datum004.exponent
    Elkies28.K28Z043.datum002.root Elkies28.K28Z043.datum003.root Elkies28.K28Z043.datum004.root
    90419 90420 90421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum002 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum002 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum002 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum003 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum003 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum003 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum004 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum004 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum004 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148743) =
      [(90419, 2), (90420, 2), (90421, 2)])

/-- Fully split scalar CSR row 148744, above 1166579. -/
theorem row_148744 : ordinaryPi (FullData.A.row (148744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1166579) := ⟨Elkies28.K28Z043.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148744 : Fin 149155) 1166579
    Elkies28.K28Z043.datum011.translatedRoot Elkies28.K28Z043.datum012.translatedRoot Elkies28.K28Z043.datum013.translatedRoot
    Elkies28.K28Z043.datum011.exponent Elkies28.K28Z043.datum012.exponent Elkies28.K28Z043.datum013.exponent
    Elkies28.K28Z043.datum011.root Elkies28.K28Z043.datum012.root Elkies28.K28Z043.datum013.root
    90428 90429 90430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum011 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum011 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum011 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum012 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum012 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum012 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum013 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum013 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum013 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148744) =
      [(90428, 2), (90429, 2), (90430, 2)])

/-- Fully split scalar CSR row 148745, above 1166927. -/
theorem row_148745 : ordinaryPi (FullData.A.row (148745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1166927) := ⟨Elkies28.K28Z043.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148745 : Fin 149155) 1166927
    Elkies28.K28Z043.datum026.translatedRoot Elkies28.K28Z043.datum027.translatedRoot Elkies28.K28Z043.datum028.translatedRoot
    Elkies28.K28Z043.datum026.exponent Elkies28.K28Z043.datum027.exponent Elkies28.K28Z043.datum028.exponent
    Elkies28.K28Z043.datum026.root Elkies28.K28Z043.datum027.root Elkies28.K28Z043.datum028.root
    90443 90444 90445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum026 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum026 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum026 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum027 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum027 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum027 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum028 ∈ Elkies28.K28C452.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum028 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum028 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨90445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148745) =
      [(90443, 2), (90444, 2), (90445, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
