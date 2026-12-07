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
/-- Fully split scalar CSR row 139246, above 398591. -/
theorem row_139246 : ordinaryPi (FullData.A.row (139246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398591) := ⟨Elkies28.K28Q040.datum225.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139246 : Fin 149155) 398591
    Elkies28.K28Q040.datum225.translatedRoot Elkies28.K28Q040.datum226.translatedRoot Elkies28.K28Q040.datum227.translatedRoot
    Elkies28.K28Q040.datum225.exponent Elkies28.K28Q040.datum226.exponent Elkies28.K28Q040.datum227.exponent
    Elkies28.K28Q040.datum225.root Elkies28.K28Q040.datum226.root Elkies28.K28Q040.datum227.root
    33642 33643 33644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum225 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum225 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum226 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum226 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum227 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum227 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139246) =
      [(33642, 2), (33643, 2), (33644, 2)])

/-- Fully split scalar CSR row 139247, above 398609. -/
theorem row_139247 : ordinaryPi (FullData.A.row (139247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398609) := ⟨Elkies28.K28Q040.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139247 : Fin 149155) 398609
    Elkies28.K28Q040.datum228.translatedRoot Elkies28.K28Q040.datum229.translatedRoot Elkies28.K28Q040.datum230.translatedRoot
    Elkies28.K28Q040.datum228.exponent Elkies28.K28Q040.datum229.exponent Elkies28.K28Q040.datum230.exponent
    Elkies28.K28Q040.datum228.root Elkies28.K28Q040.datum229.root Elkies28.K28Q040.datum230.root
    33645 33646 33647
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum228 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum228 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum229 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum229 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum230 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum230 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum230 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33647, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139247) =
      [(33645, 2), (33646, 2), (33647, 2)])

/-- Fully split scalar CSR row 139248, above 398669. -/
theorem row_139248 : ordinaryPi (FullData.A.row (139248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398669) := ⟨Elkies28.K28Q040.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139248 : Fin 149155) 398669
    Elkies28.K28Q040.datum233.translatedRoot Elkies28.K28Q040.datum234.translatedRoot Elkies28.K28Q040.datum235.translatedRoot
    Elkies28.K28Q040.datum233.exponent Elkies28.K28Q040.datum234.exponent Elkies28.K28Q040.datum235.exponent
    Elkies28.K28Q040.datum233.root Elkies28.K28Q040.datum234.root Elkies28.K28Q040.datum235.root
    33650 33651 33652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum233 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum233 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum234 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum234 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum235 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum235 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139248) =
      [(33650, 2), (33651, 2), (33652, 2)])

/-- Fully split scalar CSR row 139249, above 398683. -/
theorem row_139249 : ordinaryPi (FullData.A.row (139249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 398683) := ⟨Elkies28.K28Q040.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139249 : Fin 149155) 398683
    Elkies28.K28Q040.datum236.translatedRoot Elkies28.K28Q040.datum237.translatedRoot Elkies28.K28Q040.datum238.translatedRoot
    Elkies28.K28Q040.datum236.exponent Elkies28.K28Q040.datum237.exponent Elkies28.K28Q040.datum238.exponent
    Elkies28.K28Q040.datum236.root Elkies28.K28Q040.datum237.root Elkies28.K28Q040.datum238.root
    33653 33654 33655
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum236 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum236 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum237 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum237 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum237 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum238 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum238 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum238 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33655, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139249) =
      [(33653, 2), (33654, 2), (33655, 2)])

/-- Fully split scalar CSR row 139250, above 399031. -/
theorem row_139250 : ordinaryPi (FullData.A.row (139250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399031) := ⟨Elkies28.K28Q040.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139250 : Fin 149155) 399031
    Elkies28.K28Q040.datum250.translatedRoot Elkies28.K28Q040.datum251.translatedRoot Elkies28.K28Q040.datum252.translatedRoot
    Elkies28.K28Q040.datum250.exponent Elkies28.K28Q040.datum251.exponent Elkies28.K28Q040.datum252.exponent
    Elkies28.K28Q040.datum250.root Elkies28.K28Q040.datum251.root Elkies28.K28Q040.datum252.root
    33667 33668 33669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum250 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum250 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum251 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum251 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum252 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum252 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139250) =
      [(33667, 2), (33668, 2), (33669, 2)])

/-- Fully split scalar CSR row 139251, above 399067. -/
theorem row_139251 : ordinaryPi (FullData.A.row (139251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399067) := ⟨Elkies28.K28Q040.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139251 : Fin 149155) 399067
    Elkies28.K28Q040.datum254.translatedRoot Elkies28.K28Q040.datum255.translatedRoot Elkies28.K28Q040.datum256.translatedRoot
    Elkies28.K28Q040.datum254.exponent Elkies28.K28Q040.datum255.exponent Elkies28.K28Q040.datum256.exponent
    Elkies28.K28Q040.datum254.root Elkies28.K28Q040.datum255.root Elkies28.K28Q040.datum256.root
    33671 33672 33673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum254 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum254 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum255 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum255 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum256 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum256 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139251) =
      [(33671, 2), (33672, 2), (33673, 2)])

/-- Fully split scalar CSR row 139252, above 399079. -/
theorem row_139252 : ordinaryPi (FullData.A.row (139252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399079) := ⟨Elkies28.K28Q040.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139252 : Fin 149155) 399079
    Elkies28.K28Q040.datum258.translatedRoot Elkies28.K28Q040.datum259.translatedRoot Elkies28.K28Q040.datum260.translatedRoot
    Elkies28.K28Q040.datum258.exponent Elkies28.K28Q040.datum259.exponent Elkies28.K28Q040.datum260.exponent
    Elkies28.K28Q040.datum258.root Elkies28.K28Q040.datum259.root Elkies28.K28Q040.datum260.root
    33675 33676 33677
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum258 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum258 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum259 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum259 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum260 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum260 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33677, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139252) =
      [(33675, 2), (33676, 2), (33677, 2)])

/-- Fully split scalar CSR row 139253, above 399227. -/
theorem row_139253 : ordinaryPi (FullData.A.row (139253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399227) := ⟨Elkies28.K28Q040.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139253 : Fin 149155) 399227
    Elkies28.K28Q040.datum269.translatedRoot Elkies28.K28Q040.datum270.translatedRoot Elkies28.K28Q040.datum271.translatedRoot
    Elkies28.K28Q040.datum269.exponent Elkies28.K28Q040.datum270.exponent Elkies28.K28Q040.datum271.exponent
    Elkies28.K28Q040.datum269.root Elkies28.K28Q040.datum270.root Elkies28.K28Q040.datum271.root
    33686 33687 33688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum269 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum269 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum270 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum270 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum270 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum271 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum271 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139253) =
      [(33686, 2), (33687, 2), (33688, 2)])

/-- Fully split scalar CSR row 139254, above 399271. -/
theorem row_139254 : ordinaryPi (FullData.A.row (139254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399271) := ⟨Elkies28.K28Q040.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139254 : Fin 149155) 399271
    Elkies28.K28Q040.datum273.translatedRoot Elkies28.K28Q040.datum274.translatedRoot Elkies28.K28Q040.datum275.translatedRoot
    Elkies28.K28Q040.datum273.exponent Elkies28.K28Q040.datum274.exponent Elkies28.K28Q040.datum275.exponent
    Elkies28.K28Q040.datum273.root Elkies28.K28Q040.datum274.root Elkies28.K28Q040.datum275.root
    33690 33691 33692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum273 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum273 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum274 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum274 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum275 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum275 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum275 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139254) =
      [(33690, 2), (33691, 2), (33692, 2)])

/-- Fully split scalar CSR row 139255, above 399403. -/
theorem row_139255 : ordinaryPi (FullData.A.row (139255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399403) := ⟨Elkies28.K28Q040.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139255 : Fin 149155) 399403
    Elkies28.K28Q040.datum277.translatedRoot Elkies28.K28Q040.datum278.translatedRoot Elkies28.K28Q040.datum279.translatedRoot
    Elkies28.K28Q040.datum277.exponent Elkies28.K28Q040.datum278.exponent Elkies28.K28Q040.datum279.exponent
    Elkies28.K28Q040.datum277.root Elkies28.K28Q040.datum278.root Elkies28.K28Q040.datum279.root
    33694 33695 33696
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum277 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum277 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum278 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum278 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum279 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum279 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33696, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139255) =
      [(33694, 2), (33695, 2), (33696, 2)])

/-- Fully split scalar CSR row 139256, above 399613. -/
theorem row_139256 : ordinaryPi (FullData.A.row (139256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399613) := ⟨Elkies28.K28Q040.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139256 : Fin 149155) 399613
    Elkies28.K28Q040.datum290.translatedRoot Elkies28.K28Q040.datum291.translatedRoot Elkies28.K28Q040.datum292.translatedRoot
    Elkies28.K28Q040.datum290.exponent Elkies28.K28Q040.datum291.exponent Elkies28.K28Q040.datum292.exponent
    Elkies28.K28Q040.datum290.root Elkies28.K28Q040.datum291.root Elkies28.K28Q040.datum292.root
    33707 33708 33709
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum290 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum290 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum290 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum291 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum291 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum292 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum292 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33709, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139256) =
      [(33707, 2), (33708, 2), (33709, 2)])

/-- Fully split scalar CSR row 139257, above 399617. -/
theorem row_139257 : ordinaryPi (FullData.A.row (139257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399617) := ⟨Elkies28.K28Q040.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139257 : Fin 149155) 399617
    Elkies28.K28Q040.datum293.translatedRoot Elkies28.K28Q040.datum294.translatedRoot Elkies28.K28Q040.datum295.translatedRoot
    Elkies28.K28Q040.datum293.exponent Elkies28.K28Q040.datum294.exponent Elkies28.K28Q040.datum295.exponent
    Elkies28.K28Q040.datum293.root Elkies28.K28Q040.datum294.root Elkies28.K28Q040.datum295.root
    33710 33711 33712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum293 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum293 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum294 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum294 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum295 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum295 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum295 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139257) =
      [(33710, 2), (33711, 2), (33712, 2)])

/-- Fully split scalar CSR row 139258, above 399677. -/
theorem row_139258 : ordinaryPi (FullData.A.row (139258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399677) := ⟨Elkies28.K28Q040.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139258 : Fin 149155) 399677
    Elkies28.K28Q040.datum299.translatedRoot Elkies28.K28Q040.datum300.translatedRoot Elkies28.K28Q040.datum301.translatedRoot
    Elkies28.K28Q040.datum299.exponent Elkies28.K28Q040.datum300.exponent Elkies28.K28Q040.datum301.exponent
    Elkies28.K28Q040.datum299.root Elkies28.K28Q040.datum300.root Elkies28.K28Q040.datum301.root
    33716 33717 33718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum299 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum299 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum299 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum300 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum300 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum300 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum301 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum301 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139258) =
      [(33716, 2), (33717, 2), (33718, 2)])

/-- Fully split scalar CSR row 139259, above 399727. -/
theorem row_139259 : ordinaryPi (FullData.A.row (139259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399727) := ⟨Elkies28.K28Q040.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139259 : Fin 149155) 399727
    Elkies28.K28Q040.datum304.translatedRoot Elkies28.K28Q040.datum305.translatedRoot Elkies28.K28Q040.datum306.translatedRoot
    Elkies28.K28Q040.datum304.exponent Elkies28.K28Q040.datum305.exponent Elkies28.K28Q040.datum306.exponent
    Elkies28.K28Q040.datum304.root Elkies28.K28Q040.datum305.root Elkies28.K28Q040.datum306.root
    33721 33722 33723
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum304 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum304 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum305 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum305 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum306 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum306 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33723, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139259) =
      [(33721, 2), (33722, 2), (33723, 2)])

/-- Fully split scalar CSR row 139260, above 399761. -/
theorem row_139260 : ordinaryPi (FullData.A.row (139260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399761) := ⟨Elkies28.K28Q040.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139260 : Fin 149155) 399761
    Elkies28.K28Q040.datum309.translatedRoot Elkies28.K28Q040.datum310.translatedRoot Elkies28.K28Q040.datum311.translatedRoot
    Elkies28.K28Q040.datum309.exponent Elkies28.K28Q040.datum310.exponent Elkies28.K28Q040.datum311.exponent
    Elkies28.K28Q040.datum309.root Elkies28.K28Q040.datum310.root Elkies28.K28Q040.datum311.root
    33726 33727 33728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum309 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum309 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum310 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum310 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum311 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum311 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum311 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139260) =
      [(33726, 2), (33727, 2), (33728, 2)])

/-- Fully split scalar CSR row 139261, above 399787. -/
theorem row_139261 : ordinaryPi (FullData.A.row (139261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399787) := ⟨Elkies28.K28Q040.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139261 : Fin 149155) 399787
    Elkies28.K28Q040.datum312.translatedRoot Elkies28.K28Q040.datum313.translatedRoot Elkies28.K28Q040.datum314.translatedRoot
    Elkies28.K28Q040.datum312.exponent Elkies28.K28Q040.datum313.exponent Elkies28.K28Q040.datum314.exponent
    Elkies28.K28Q040.datum312.root Elkies28.K28Q040.datum313.root Elkies28.K28Q040.datum314.root
    33729 33730 33731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum312 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum312 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum312 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum313 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum313 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum313 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum314 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum314 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum314 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139261) =
      [(33729, 2), (33730, 2), (33731, 2)])

/-- Fully split scalar CSR row 139262, above 399793. -/
theorem row_139262 : ordinaryPi (FullData.A.row (139262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399793) := ⟨Elkies28.K28Q040.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139262 : Fin 149155) 399793
    Elkies28.K28Q040.datum315.translatedRoot Elkies28.K28Q040.datum316.translatedRoot Elkies28.K28Q040.datum317.translatedRoot
    Elkies28.K28Q040.datum315.exponent Elkies28.K28Q040.datum316.exponent Elkies28.K28Q040.datum317.exponent
    Elkies28.K28Q040.datum315.root Elkies28.K28Q040.datum316.root Elkies28.K28Q040.datum317.root
    33732 33733 33734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum315 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum315 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum316 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum316 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum316 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum317 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum317 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139262) =
      [(33732, 2), (33733, 2), (33734, 2)])

/-- Fully split scalar CSR row 139263, above 399851. -/
theorem row_139263 : ordinaryPi (FullData.A.row (139263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399851) := ⟨Elkies28.K28Q040.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139263 : Fin 149155) 399851
    Elkies28.K28Q040.datum318.translatedRoot Elkies28.K28Q040.datum319.translatedRoot Elkies28.K28Q040.datum320.translatedRoot
    Elkies28.K28Q040.datum318.exponent Elkies28.K28Q040.datum319.exponent Elkies28.K28Q040.datum320.exponent
    Elkies28.K28Q040.datum318.root Elkies28.K28Q040.datum319.root Elkies28.K28Q040.datum320.root
    33735 33736 33737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum318 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum318 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum319 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum319 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum320 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum320 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum320 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139263) =
      [(33735, 2), (33736, 2), (33737, 2)])

/-- Fully split scalar CSR row 139264, above 399853. -/
theorem row_139264 : ordinaryPi (FullData.A.row (139264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399853) := ⟨Elkies28.K28Q040.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139264 : Fin 149155) 399853
    Elkies28.K28Q040.datum321.translatedRoot Elkies28.K28Q040.datum322.translatedRoot Elkies28.K28Q040.datum323.translatedRoot
    Elkies28.K28Q040.datum321.exponent Elkies28.K28Q040.datum322.exponent Elkies28.K28Q040.datum323.exponent
    Elkies28.K28Q040.datum321.root Elkies28.K28Q040.datum322.root Elkies28.K28Q040.datum323.root
    33738 33739 33740
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum321 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum321 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum322 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum322 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum323 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum323 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33740, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139264) =
      [(33738, 2), (33739, 2), (33740, 2)])

/-- Fully split scalar CSR row 139265, above 399913. -/
theorem row_139265 : ordinaryPi (FullData.A.row (139265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399913) := ⟨Elkies28.K28Q040.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139265 : Fin 149155) 399913
    Elkies28.K28Q040.datum327.translatedRoot Elkies28.K28Q040.datum328.translatedRoot Elkies28.K28Q040.datum329.translatedRoot
    Elkies28.K28Q040.datum327.exponent Elkies28.K28Q040.datum328.exponent Elkies28.K28Q040.datum329.exponent
    Elkies28.K28Q040.datum327.root Elkies28.K28Q040.datum328.root Elkies28.K28Q040.datum329.root
    33744 33745 33746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum327 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum327 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum327 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum328 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum328 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum329 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum329 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139265) =
      [(33744, 2), (33745, 2), (33746, 2)])

/-- Fully split scalar CSR row 139266, above 399941. -/
theorem row_139266 : ordinaryPi (FullData.A.row (139266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399941) := ⟨Elkies28.K28Q040.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139266 : Fin 149155) 399941
    Elkies28.K28Q040.datum330.translatedRoot Elkies28.K28Q040.datum331.translatedRoot Elkies28.K28Q040.datum332.translatedRoot
    Elkies28.K28Q040.datum330.exponent Elkies28.K28Q040.datum331.exponent Elkies28.K28Q040.datum332.exponent
    Elkies28.K28Q040.datum330.root Elkies28.K28Q040.datum331.root Elkies28.K28Q040.datum332.root
    33747 33748 33749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum330 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum330 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum331 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum331 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum332 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum332 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139266) =
      [(33747, 2), (33748, 2), (33749, 2)])

/-- Fully split scalar CSR row 139267, above 399979. -/
theorem row_139267 : ordinaryPi (FullData.A.row (139267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 399979) := ⟨Elkies28.K28Q040.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139267 : Fin 149155) 399979
    Elkies28.K28Q040.datum333.translatedRoot Elkies28.K28Q040.datum334.translatedRoot Elkies28.K28Q040.datum335.translatedRoot
    Elkies28.K28Q040.datum333.exponent Elkies28.K28Q040.datum334.exponent Elkies28.K28Q040.datum335.exponent
    Elkies28.K28Q040.datum333.root Elkies28.K28Q040.datum334.root Elkies28.K28Q040.datum335.root
    33750 33751 33752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum333 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum333 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum334 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum334 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum335 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum335 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139267) =
      [(33750, 2), (33751, 2), (33752, 2)])

/-- Fully split scalar CSR row 139268, above 400031. -/
theorem row_139268 : ordinaryPi (FullData.A.row (139268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400031) := ⟨Elkies28.K28Q040.datum337.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139268 : Fin 149155) 400031
    Elkies28.K28Q040.datum337.translatedRoot Elkies28.K28Q040.datum338.translatedRoot Elkies28.K28Q040.datum339.translatedRoot
    Elkies28.K28Q040.datum337.exponent Elkies28.K28Q040.datum338.exponent Elkies28.K28Q040.datum339.exponent
    Elkies28.K28Q040.datum337.root Elkies28.K28Q040.datum338.root Elkies28.K28Q040.datum339.root
    33754 33755 33756
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum337 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum337 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum338 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum338 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum339 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum339 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum339 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33756, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139268) =
      [(33754, 2), (33755, 2), (33756, 2)])

/-- Fully split scalar CSR row 139269, above 400067. -/
theorem row_139269 : ordinaryPi (FullData.A.row (139269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400067) := ⟨Elkies28.K28Q040.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139269 : Fin 149155) 400067
    Elkies28.K28Q040.datum342.translatedRoot Elkies28.K28Q040.datum343.translatedRoot Elkies28.K28Q040.datum344.translatedRoot
    Elkies28.K28Q040.datum342.exponent Elkies28.K28Q040.datum343.exponent Elkies28.K28Q040.datum344.exponent
    Elkies28.K28Q040.datum342.root Elkies28.K28Q040.datum343.root Elkies28.K28Q040.datum344.root
    33759 33760 33761
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum342 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum342 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum343 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum343 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum344 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum344 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33761, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139269) =
      [(33759, 2), (33760, 2), (33761, 2)])

/-- Fully split scalar CSR row 139270, above 400151. -/
theorem row_139270 : ordinaryPi (FullData.A.row (139270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400151) := ⟨Elkies28.K28Q040.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139270 : Fin 149155) 400151
    Elkies28.K28Q040.datum350.translatedRoot Elkies28.K28Q040.datum351.translatedRoot Elkies28.K28Q040.datum352.translatedRoot
    Elkies28.K28Q040.datum350.exponent Elkies28.K28Q040.datum351.exponent Elkies28.K28Q040.datum352.exponent
    Elkies28.K28Q040.datum350.root Elkies28.K28Q040.datum351.root Elkies28.K28Q040.datum352.root
    33767 33768 33769
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum350 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum350 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum351 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum351 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum352 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum352 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33769, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139270) =
      [(33767, 2), (33768, 2), (33769, 2)])

/-- Fully split scalar CSR row 139271, above 400217. -/
theorem row_139271 : ordinaryPi (FullData.A.row (139271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400217) := ⟨Elkies28.K28Q040.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139271 : Fin 149155) 400217
    Elkies28.K28Q040.datum355.translatedRoot Elkies28.K28Q040.datum356.translatedRoot Elkies28.K28Q040.datum357.translatedRoot
    Elkies28.K28Q040.datum355.exponent Elkies28.K28Q040.datum356.exponent Elkies28.K28Q040.datum357.exponent
    Elkies28.K28Q040.datum355.root Elkies28.K28Q040.datum356.root Elkies28.K28Q040.datum357.root
    33772 33773 33774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum355 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum355 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum356 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum356 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum357 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum357 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139271) =
      [(33772, 2), (33773, 2), (33774, 2)])

/-- Fully split scalar CSR row 139272, above 400247. -/
theorem row_139272 : ordinaryPi (FullData.A.row (139272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400247) := ⟨Elkies28.K28Q040.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139272 : Fin 149155) 400247
    Elkies28.K28Q040.datum360.translatedRoot Elkies28.K28Q040.datum361.translatedRoot Elkies28.K28Q040.datum362.translatedRoot
    Elkies28.K28Q040.datum360.exponent Elkies28.K28Q040.datum361.exponent Elkies28.K28Q040.datum362.exponent
    Elkies28.K28Q040.datum360.root Elkies28.K28Q040.datum361.root Elkies28.K28Q040.datum362.root
    33777 33778 33779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum360 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum360 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum361 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum361 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum362 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum362 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum362 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139272) =
      [(33777, 2), (33778, 2), (33779, 2)])

/-- Fully split scalar CSR row 139273, above 400249. -/
theorem row_139273 : ordinaryPi (FullData.A.row (139273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400249) := ⟨Elkies28.K28Q040.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139273 : Fin 149155) 400249
    Elkies28.K28Q040.datum363.translatedRoot Elkies28.K28Q040.datum364.translatedRoot Elkies28.K28Q040.datum365.translatedRoot
    Elkies28.K28Q040.datum363.exponent Elkies28.K28Q040.datum364.exponent Elkies28.K28Q040.datum365.exponent
    Elkies28.K28Q040.datum363.root Elkies28.K28Q040.datum364.root Elkies28.K28Q040.datum365.root
    33780 33781 33782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum363 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum363 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum364 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum364 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum364 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum365 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum365 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum365 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139273) =
      [(33780, 2), (33781, 2), (33782, 2)])

/-- Fully split scalar CSR row 139274, above 400261. -/
theorem row_139274 : ordinaryPi (FullData.A.row (139274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400261) := ⟨Elkies28.K28Q040.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139274 : Fin 149155) 400261
    Elkies28.K28Q040.datum366.translatedRoot Elkies28.K28Q040.datum367.translatedRoot Elkies28.K28Q040.datum368.translatedRoot
    Elkies28.K28Q040.datum366.exponent Elkies28.K28Q040.datum367.exponent Elkies28.K28Q040.datum368.exponent
    Elkies28.K28Q040.datum366.root Elkies28.K28Q040.datum367.root Elkies28.K28Q040.datum368.root
    33783 33784 33785
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum366 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum366 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum366 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum367 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum367 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum367 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum368 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum368 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum368 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33785, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139274) =
      [(33783, 2), (33784, 2), (33785, 2)])

/-- Fully split scalar CSR row 139275, above 400297. -/
theorem row_139275 : ordinaryPi (FullData.A.row (139275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400297) := ⟨Elkies28.K28Q040.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139275 : Fin 149155) 400297
    Elkies28.K28Q040.datum370.translatedRoot Elkies28.K28Q040.datum371.translatedRoot Elkies28.K28Q040.datum372.translatedRoot
    Elkies28.K28Q040.datum370.exponent Elkies28.K28Q040.datum371.exponent Elkies28.K28Q040.datum372.exponent
    Elkies28.K28Q040.datum370.root Elkies28.K28Q040.datum371.root Elkies28.K28Q040.datum372.root
    33787 33788 33789
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum370 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum370 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum370 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum371 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum371 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum372 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum372 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33789, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139275) =
      [(33787, 2), (33788, 2), (33789, 2)])

/-- Fully split scalar CSR row 139276, above 400339. -/
theorem row_139276 : ordinaryPi (FullData.A.row (139276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400339) := ⟨Elkies28.K28Q040.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139276 : Fin 149155) 400339
    Elkies28.K28Q040.datum376.translatedRoot Elkies28.K28Q040.datum377.translatedRoot Elkies28.K28Q040.datum378.translatedRoot
    Elkies28.K28Q040.datum376.exponent Elkies28.K28Q040.datum377.exponent Elkies28.K28Q040.datum378.exponent
    Elkies28.K28Q040.datum376.root Elkies28.K28Q040.datum377.root Elkies28.K28Q040.datum378.root
    33793 33794 33795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum376 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum376 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum377 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum377 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum377 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum378 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum378 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139276) =
      [(33793, 2), (33794, 2), (33795, 2)])

/-- Fully split scalar CSR row 139277, above 400391. -/
theorem row_139277 : ordinaryPi (FullData.A.row (139277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400391) := ⟨Elkies28.K28Q040.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139277 : Fin 149155) 400391
    Elkies28.K28Q040.datum380.translatedRoot Elkies28.K28Q040.datum381.translatedRoot Elkies28.K28Q040.datum382.translatedRoot
    Elkies28.K28Q040.datum380.exponent Elkies28.K28Q040.datum381.exponent Elkies28.K28Q040.datum382.exponent
    Elkies28.K28Q040.datum380.root Elkies28.K28Q040.datum381.root Elkies28.K28Q040.datum382.root
    33797 33798 33799
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum380 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum380 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum381 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum381 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum382 ∈ Elkies28.K28C168.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum382 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33799, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139277) =
      [(33797, 2), (33798, 2), (33799, 2)])

/-- Fully split scalar CSR row 139278, above 400429. -/
theorem row_139278 : ordinaryPi (FullData.A.row (139278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400429) := ⟨Elkies28.K28Q040.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139278 : Fin 149155) 400429
    Elkies28.K28Q040.datum383.translatedRoot Elkies28.K28Q040.datum384.translatedRoot Elkies28.K28Q040.datum385.translatedRoot
    Elkies28.K28Q040.datum383.exponent Elkies28.K28Q040.datum384.exponent Elkies28.K28Q040.datum385.exponent
    Elkies28.K28Q040.datum383.root Elkies28.K28Q040.datum384.root Elkies28.K28Q040.datum385.root
    33800 33801 33802
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum383 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum383 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum384 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum384 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum384 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum385 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum385 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33802, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139278) =
      [(33800, 2), (33801, 2), (33802, 2)])

/-- Fully split scalar CSR row 139279, above 400481. -/
theorem row_139279 : ordinaryPi (FullData.A.row (139279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400481) := ⟨Elkies28.K28Q040.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139279 : Fin 149155) 400481
    Elkies28.K28Q040.datum388.translatedRoot Elkies28.K28Q040.datum389.translatedRoot Elkies28.K28Q040.datum390.translatedRoot
    Elkies28.K28Q040.datum388.exponent Elkies28.K28Q040.datum389.exponent Elkies28.K28Q040.datum390.exponent
    Elkies28.K28Q040.datum388.root Elkies28.K28Q040.datum389.root Elkies28.K28Q040.datum390.root
    33805 33806 33807
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum388 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum388 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum389 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum389 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum390 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum390 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33807, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139279) =
      [(33805, 2), (33806, 2), (33807, 2)])

/-- Fully split scalar CSR row 139280, above 400559. -/
theorem row_139280 : ordinaryPi (FullData.A.row (139280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400559) := ⟨Elkies28.K28Q040.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139280 : Fin 149155) 400559
    Elkies28.K28Q040.datum391.translatedRoot Elkies28.K28Q040.datum392.translatedRoot Elkies28.K28Q040.datum393.translatedRoot
    Elkies28.K28Q040.datum391.exponent Elkies28.K28Q040.datum392.exponent Elkies28.K28Q040.datum393.exponent
    Elkies28.K28Q040.datum391.root Elkies28.K28Q040.datum392.root Elkies28.K28Q040.datum393.root
    33808 33809 33810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum391 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum391 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum392 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum392 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum392 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum393 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum393 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum393 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139280) =
      [(33808, 2), (33809, 2), (33810, 2)])

/-- Fully split scalar CSR row 139281, above 400681. -/
theorem row_139281 : ordinaryPi (FullData.A.row (139281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400681) := ⟨Elkies28.K28Q040.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139281 : Fin 149155) 400681
    Elkies28.K28Q040.datum399.translatedRoot Elkies28.K28Q041.datum000.translatedRoot Elkies28.K28Q041.datum001.translatedRoot
    Elkies28.K28Q040.datum399.exponent Elkies28.K28Q041.datum000.exponent Elkies28.K28Q041.datum001.exponent
    Elkies28.K28Q040.datum399.root Elkies28.K28Q041.datum000.root Elkies28.K28Q041.datum001.root
    33816 33817 33818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum399 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum399 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum000 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum000 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum001 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum001 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139281) =
      [(33816, 2), (33817, 2), (33818, 2)])

/-- Fully split scalar CSR row 139282, above 400703. -/
theorem row_139282 : ordinaryPi (FullData.A.row (139282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400703) := ⟨Elkies28.K28Q041.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139282 : Fin 149155) 400703
    Elkies28.K28Q041.datum002.translatedRoot Elkies28.K28Q041.datum003.translatedRoot Elkies28.K28Q041.datum004.translatedRoot
    Elkies28.K28Q041.datum002.exponent Elkies28.K28Q041.datum003.exponent Elkies28.K28Q041.datum004.exponent
    Elkies28.K28Q041.datum002.root Elkies28.K28Q041.datum003.root Elkies28.K28Q041.datum004.root
    33819 33820 33821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum002 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum002 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum002 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum003 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum003 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum003 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum004 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum004 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum004 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139282) =
      [(33819, 2), (33820, 2), (33821, 2)])

/-- Fully split scalar CSR row 139283, above 400927. -/
theorem row_139283 : ordinaryPi (FullData.A.row (139283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 400927) := ⟨Elkies28.K28Q041.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139283 : Fin 149155) 400927
    Elkies28.K28Q041.datum012.translatedRoot Elkies28.K28Q041.datum013.translatedRoot Elkies28.K28Q041.datum014.translatedRoot
    Elkies28.K28Q041.datum012.exponent Elkies28.K28Q041.datum013.exponent Elkies28.K28Q041.datum014.exponent
    Elkies28.K28Q041.datum012.root Elkies28.K28Q041.datum013.root Elkies28.K28Q041.datum014.root
    33829 33830 33831
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum012 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum012 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum013 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum013 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum014 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum014 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33831, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139283) =
      [(33829, 2), (33830, 2), (33831, 2)])

/-- Fully split scalar CSR row 139284, above 401209. -/
theorem row_139284 : ordinaryPi (FullData.A.row (139284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 401209) := ⟨Elkies28.K28Q041.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139284 : Fin 149155) 401209
    Elkies28.K28Q041.datum028.translatedRoot Elkies28.K28Q041.datum029.translatedRoot Elkies28.K28Q041.datum030.translatedRoot
    Elkies28.K28Q041.datum028.exponent Elkies28.K28Q041.datum029.exponent Elkies28.K28Q041.datum030.exponent
    Elkies28.K28Q041.datum028.root Elkies28.K28Q041.datum029.root Elkies28.K28Q041.datum030.root
    33845 33846 33847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum028 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum028 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum028 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum029 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum029 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum029 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum030 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum030 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum030 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139284) =
      [(33845, 2), (33846, 2), (33847, 2)])

/-- Fully split scalar CSR row 139285, above 401243. -/
theorem row_139285 : ordinaryPi (FullData.A.row (139285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 401243) := ⟨Elkies28.K28Q041.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139285 : Fin 149155) 401243
    Elkies28.K28Q041.datum031.translatedRoot Elkies28.K28Q041.datum032.translatedRoot Elkies28.K28Q041.datum033.translatedRoot
    Elkies28.K28Q041.datum031.exponent Elkies28.K28Q041.datum032.exponent Elkies28.K28Q041.datum033.exponent
    Elkies28.K28Q041.datum031.root Elkies28.K28Q041.datum032.root Elkies28.K28Q041.datum033.root
    33848 33849 33850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum031 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum031 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum032 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum032 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum032 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum033 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum033 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum033 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139285) =
      [(33848, 2), (33849, 2), (33850, 2)])

/-- Fully split scalar CSR row 139286, above 401347. -/
theorem row_139286 : ordinaryPi (FullData.A.row (139286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 401347) := ⟨Elkies28.K28Q041.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139286 : Fin 149155) 401347
    Elkies28.K28Q041.datum038.translatedRoot Elkies28.K28Q041.datum039.translatedRoot Elkies28.K28Q041.datum040.translatedRoot
    Elkies28.K28Q041.datum038.exponent Elkies28.K28Q041.datum039.exponent Elkies28.K28Q041.datum040.exponent
    Elkies28.K28Q041.datum038.root Elkies28.K28Q041.datum039.root Elkies28.K28Q041.datum040.root
    33855 33856 33857
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum038 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum038 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum039 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum039 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum040 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum040 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum040 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33857, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139286) =
      [(33855, 2), (33856, 2), (33857, 2)])

/-- Fully split scalar CSR row 139287, above 401519. -/
theorem row_139287 : ordinaryPi (FullData.A.row (139287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 401519) := ⟨Elkies28.K28Q041.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139287 : Fin 149155) 401519
    Elkies28.K28Q041.datum046.translatedRoot Elkies28.K28Q041.datum047.translatedRoot Elkies28.K28Q041.datum048.translatedRoot
    Elkies28.K28Q041.datum046.exponent Elkies28.K28Q041.datum047.exponent Elkies28.K28Q041.datum048.exponent
    Elkies28.K28Q041.datum046.root Elkies28.K28Q041.datum047.root Elkies28.K28Q041.datum048.root
    33863 33864 33865
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum046 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum046 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum046 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum047 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum047 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum048 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum048 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33865, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139287) =
      [(33863, 2), (33864, 2), (33865, 2)])

/-- Fully split scalar CSR row 139288, above 401537. -/
theorem row_139288 : ordinaryPi (FullData.A.row (139288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 401537) := ⟨Elkies28.K28Q041.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139288 : Fin 149155) 401537
    Elkies28.K28Q041.datum049.translatedRoot Elkies28.K28Q041.datum050.translatedRoot Elkies28.K28Q041.datum051.translatedRoot
    Elkies28.K28Q041.datum049.exponent Elkies28.K28Q041.datum050.exponent Elkies28.K28Q041.datum051.exponent
    Elkies28.K28Q041.datum049.root Elkies28.K28Q041.datum050.root Elkies28.K28Q041.datum051.root
    33866 33867 33868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum049 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum049 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum049 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum050 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum050 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum051 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum051 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139288) =
      [(33866, 2), (33867, 2), (33868, 2)])

/-- Fully split scalar CSR row 139289, above 401587. -/
theorem row_139289 : ordinaryPi (FullData.A.row (139289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 401587) := ⟨Elkies28.K28Q041.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139289 : Fin 149155) 401587
    Elkies28.K28Q041.datum054.translatedRoot Elkies28.K28Q041.datum055.translatedRoot Elkies28.K28Q041.datum056.translatedRoot
    Elkies28.K28Q041.datum054.exponent Elkies28.K28Q041.datum055.exponent Elkies28.K28Q041.datum056.exponent
    Elkies28.K28Q041.datum054.root Elkies28.K28Q041.datum055.root Elkies28.K28Q041.datum056.root
    33871 33872 33873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum054 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum054 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum055 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum055 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum056 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum056 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139289) =
      [(33871, 2), (33872, 2), (33873, 2)])

/-- Fully split scalar CSR row 139290, above 401903. -/
theorem row_139290 : ordinaryPi (FullData.A.row (139290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 401903) := ⟨Elkies28.K28Q041.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139290 : Fin 149155) 401903
    Elkies28.K28Q041.datum065.translatedRoot Elkies28.K28Q041.datum066.translatedRoot Elkies28.K28Q041.datum067.translatedRoot
    Elkies28.K28Q041.datum065.exponent Elkies28.K28Q041.datum066.exponent Elkies28.K28Q041.datum067.exponent
    Elkies28.K28Q041.datum065.root Elkies28.K28Q041.datum066.root Elkies28.K28Q041.datum067.root
    33882 33883 33884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum065 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum065 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum066 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum066 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum067 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum067 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum067 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139290) =
      [(33882, 2), (33883, 2), (33884, 2)])

/-- Fully split scalar CSR row 139291, above 401939. -/
theorem row_139291 : ordinaryPi (FullData.A.row (139291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 401939) := ⟨Elkies28.K28Q041.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139291 : Fin 149155) 401939
    Elkies28.K28Q041.datum068.translatedRoot Elkies28.K28Q041.datum069.translatedRoot Elkies28.K28Q041.datum070.translatedRoot
    Elkies28.K28Q041.datum068.exponent Elkies28.K28Q041.datum069.exponent Elkies28.K28Q041.datum070.exponent
    Elkies28.K28Q041.datum068.root Elkies28.K28Q041.datum069.root Elkies28.K28Q041.datum070.root
    33885 33886 33887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum068 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum068 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum069 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum069 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum070 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum070 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139291) =
      [(33885, 2), (33886, 2), (33887, 2)])

/-- Fully split scalar CSR row 139292, above 401959. -/
theorem row_139292 : ordinaryPi (FullData.A.row (139292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 401959) := ⟨Elkies28.K28Q041.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139292 : Fin 149155) 401959
    Elkies28.K28Q041.datum072.translatedRoot Elkies28.K28Q041.datum073.translatedRoot Elkies28.K28Q041.datum074.translatedRoot
    Elkies28.K28Q041.datum072.exponent Elkies28.K28Q041.datum073.exponent Elkies28.K28Q041.datum074.exponent
    Elkies28.K28Q041.datum072.root Elkies28.K28Q041.datum073.root Elkies28.K28Q041.datum074.root
    33889 33890 33891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum072 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum072 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum072 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum073 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum073 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum073 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum074 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum074 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum074 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139292) =
      [(33889, 2), (33890, 2), (33891, 2)])

/-- Fully split scalar CSR row 139293, above 402043. -/
theorem row_139293 : ordinaryPi (FullData.A.row (139293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 402043) := ⟨Elkies28.K28Q041.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139293 : Fin 149155) 402043
    Elkies28.K28Q041.datum078.translatedRoot Elkies28.K28Q041.datum079.translatedRoot Elkies28.K28Q041.datum080.translatedRoot
    Elkies28.K28Q041.datum078.exponent Elkies28.K28Q041.datum079.exponent Elkies28.K28Q041.datum080.exponent
    Elkies28.K28Q041.datum078.root Elkies28.K28Q041.datum079.root Elkies28.K28Q041.datum080.root
    33895 33896 33897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum078 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum078 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum079 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum079 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum080 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum080 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139293) =
      [(33895, 2), (33896, 2), (33897, 2)])

/-- Fully split scalar CSR row 139294, above 402089. -/
theorem row_139294 : ordinaryPi (FullData.A.row (139294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 402089) := ⟨Elkies28.K28Q041.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139294 : Fin 149155) 402089
    Elkies28.K28Q041.datum084.translatedRoot Elkies28.K28Q041.datum085.translatedRoot Elkies28.K28Q041.datum086.translatedRoot
    Elkies28.K28Q041.datum084.exponent Elkies28.K28Q041.datum085.exponent Elkies28.K28Q041.datum086.exponent
    Elkies28.K28Q041.datum084.root Elkies28.K28Q041.datum085.root Elkies28.K28Q041.datum086.root
    33901 33902 33903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum084 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum084 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum085 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum085 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum086 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum086 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum086 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139294) =
      [(33901, 2), (33902, 2), (33903, 2)])

/-- Fully split scalar CSR row 139295, above 402091. -/
theorem row_139295 : ordinaryPi (FullData.A.row (139295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 402091) := ⟨Elkies28.K28Q041.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139295 : Fin 149155) 402091
    Elkies28.K28Q041.datum087.translatedRoot Elkies28.K28Q041.datum088.translatedRoot Elkies28.K28Q041.datum089.translatedRoot
    Elkies28.K28Q041.datum087.exponent Elkies28.K28Q041.datum088.exponent Elkies28.K28Q041.datum089.exponent
    Elkies28.K28Q041.datum087.root Elkies28.K28Q041.datum088.root Elkies28.K28Q041.datum089.root
    33904 33905 33906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum087 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum087 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum087 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum088 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum088 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum088 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum089 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum089 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139295) =
      [(33904, 2), (33905, 2), (33906, 2)])

/-- Fully split scalar CSR row 139296, above 402137. -/
theorem row_139296 : ordinaryPi (FullData.A.row (139296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 402137) := ⟨Elkies28.K28Q041.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139296 : Fin 149155) 402137
    Elkies28.K28Q041.datum091.translatedRoot Elkies28.K28Q041.datum092.translatedRoot Elkies28.K28Q041.datum093.translatedRoot
    Elkies28.K28Q041.datum091.exponent Elkies28.K28Q041.datum092.exponent Elkies28.K28Q041.datum093.exponent
    Elkies28.K28Q041.datum091.root Elkies28.K28Q041.datum092.root Elkies28.K28Q041.datum093.root
    33908 33909 33910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum091 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum091 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum092 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum092 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum092 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum093 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum093 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139296) =
      [(33908, 2), (33909, 2), (33910, 2)])

/-- Fully split scalar CSR row 139297, above 402221. -/
theorem row_139297 : ordinaryPi (FullData.A.row (139297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 402221) := ⟨Elkies28.K28Q041.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139297 : Fin 149155) 402221
    Elkies28.K28Q041.datum095.translatedRoot Elkies28.K28Q041.datum096.translatedRoot Elkies28.K28Q041.datum097.translatedRoot
    Elkies28.K28Q041.datum095.exponent Elkies28.K28Q041.datum096.exponent Elkies28.K28Q041.datum097.exponent
    Elkies28.K28Q041.datum095.root Elkies28.K28Q041.datum096.root Elkies28.K28Q041.datum097.root
    33912 33913 33914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum095 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum095 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum096 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum096 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum097 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum097 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139297) =
      [(33912, 2), (33913, 2), (33914, 2)])

/-- Fully split scalar CSR row 139298, above 402223. -/
theorem row_139298 : ordinaryPi (FullData.A.row (139298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 402223) := ⟨Elkies28.K28Q041.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139298 : Fin 149155) 402223
    Elkies28.K28Q041.datum098.translatedRoot Elkies28.K28Q041.datum099.translatedRoot Elkies28.K28Q041.datum100.translatedRoot
    Elkies28.K28Q041.datum098.exponent Elkies28.K28Q041.datum099.exponent Elkies28.K28Q041.datum100.exponent
    Elkies28.K28Q041.datum098.root Elkies28.K28Q041.datum099.root Elkies28.K28Q041.datum100.root
    33915 33916 33917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum098 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum098 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum098 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum099 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum099 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum100 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum100 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum100 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139298) =
      [(33915, 2), (33916, 2), (33917, 2)])

/-- Fully split scalar CSR row 139299, above 402331. -/
theorem row_139299 : ordinaryPi (FullData.A.row (139299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 402331) := ⟨Elkies28.K28Q041.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139299 : Fin 149155) 402331
    Elkies28.K28Q041.datum105.translatedRoot Elkies28.K28Q041.datum106.translatedRoot Elkies28.K28Q041.datum107.translatedRoot
    Elkies28.K28Q041.datum105.exponent Elkies28.K28Q041.datum106.exponent Elkies28.K28Q041.datum107.exponent
    Elkies28.K28Q041.datum105.root Elkies28.K28Q041.datum106.root Elkies28.K28Q041.datum107.root
    33922 33923 33924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum105 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum105 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum105 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum106 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum106 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum106 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum107 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum107 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum107 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139299) =
      [(33922, 2), (33923, 2), (33924, 2)])

/-- Fully split scalar CSR row 139300, above 402383. -/
theorem row_139300 : ordinaryPi (FullData.A.row (139300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 402383) := ⟨Elkies28.K28Q041.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139300 : Fin 149155) 402383
    Elkies28.K28Q041.datum110.translatedRoot Elkies28.K28Q041.datum111.translatedRoot Elkies28.K28Q041.datum112.translatedRoot
    Elkies28.K28Q041.datum110.exponent Elkies28.K28Q041.datum111.exponent Elkies28.K28Q041.datum112.exponent
    Elkies28.K28Q041.datum110.root Elkies28.K28Q041.datum111.root Elkies28.K28Q041.datum112.root
    33927 33928 33929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum110 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum110 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum111 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum111 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum112 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum112 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum112 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139300) =
      [(33927, 2), (33928, 2), (33929, 2)])

/-- Fully split scalar CSR row 139301, above 402541. -/
theorem row_139301 : ordinaryPi (FullData.A.row (139301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 402541) := ⟨Elkies28.K28Q041.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139301 : Fin 149155) 402541
    Elkies28.K28Q041.datum120.translatedRoot Elkies28.K28Q041.datum121.translatedRoot Elkies28.K28Q041.datum122.translatedRoot
    Elkies28.K28Q041.datum120.exponent Elkies28.K28Q041.datum121.exponent Elkies28.K28Q041.datum122.exponent
    Elkies28.K28Q041.datum120.root Elkies28.K28Q041.datum121.root Elkies28.K28Q041.datum122.root
    33937 33938 33939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum120 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum120 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum121 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum121 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum122 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum122 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139301) =
      [(33937, 2), (33938, 2), (33939, 2)])

/-- Fully split scalar CSR row 139302, above 402631. -/
theorem row_139302 : ordinaryPi (FullData.A.row (139302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 402631) := ⟨Elkies28.K28Q041.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139302 : Fin 149155) 402631
    Elkies28.K28Q041.datum125.translatedRoot Elkies28.K28Q041.datum126.translatedRoot Elkies28.K28Q041.datum127.translatedRoot
    Elkies28.K28Q041.datum125.exponent Elkies28.K28Q041.datum126.exponent Elkies28.K28Q041.datum127.exponent
    Elkies28.K28Q041.datum125.root Elkies28.K28Q041.datum126.root Elkies28.K28Q041.datum127.root
    33942 33943 33944
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum125 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum125 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum126 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum126 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum126 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum127 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum127 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33944, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139302) =
      [(33942, 2), (33943, 2), (33944, 2)])

/-- Fully split scalar CSR row 139303, above 402763. -/
theorem row_139303 : ordinaryPi (FullData.A.row (139303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 402763) := ⟨Elkies28.K28Q041.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139303 : Fin 149155) 402763
    Elkies28.K28Q041.datum131.translatedRoot Elkies28.K28Q041.datum132.translatedRoot Elkies28.K28Q041.datum133.translatedRoot
    Elkies28.K28Q041.datum131.exponent Elkies28.K28Q041.datum132.exponent Elkies28.K28Q041.datum133.exponent
    Elkies28.K28Q041.datum131.root Elkies28.K28Q041.datum132.root Elkies28.K28Q041.datum133.root
    33948 33949 33950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum131 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum131 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum131 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum132 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum132 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum132 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum133 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum133 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum133 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139303) =
      [(33948, 2), (33949, 2), (33950, 2)])

/-- Fully split scalar CSR row 139304, above 402869. -/
theorem row_139304 : ordinaryPi (FullData.A.row (139304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 402869) := ⟨Elkies28.K28Q041.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139304 : Fin 149155) 402869
    Elkies28.K28Q041.datum138.translatedRoot Elkies28.K28Q041.datum139.translatedRoot Elkies28.K28Q041.datum140.translatedRoot
    Elkies28.K28Q041.datum138.exponent Elkies28.K28Q041.datum139.exponent Elkies28.K28Q041.datum140.exponent
    Elkies28.K28Q041.datum138.root Elkies28.K28Q041.datum139.root Elkies28.K28Q041.datum140.root
    33955 33956 33957
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum138 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum138 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum139 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum139 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum140 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum140 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33957, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139304) =
      [(33955, 2), (33956, 2), (33957, 2)])

/-- Fully split scalar CSR row 139305, above 402947. -/
theorem row_139305 : ordinaryPi (FullData.A.row (139305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 402947) := ⟨Elkies28.K28Q041.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139305 : Fin 149155) 402947
    Elkies28.K28Q041.datum144.translatedRoot Elkies28.K28Q041.datum145.translatedRoot Elkies28.K28Q041.datum146.translatedRoot
    Elkies28.K28Q041.datum144.exponent Elkies28.K28Q041.datum145.exponent Elkies28.K28Q041.datum146.exponent
    Elkies28.K28Q041.datum144.root Elkies28.K28Q041.datum145.root Elkies28.K28Q041.datum146.root
    33961 33962 33963
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum144 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum144 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum144 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum145 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum145 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum146 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum146 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33963, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139305) =
      [(33961, 2), (33962, 2), (33963, 2)])

/-- Fully split scalar CSR row 139306, above 403267. -/
theorem row_139306 : ordinaryPi (FullData.A.row (139306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 403267) := ⟨Elkies28.K28Q041.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139306 : Fin 149155) 403267
    Elkies28.K28Q041.datum160.translatedRoot Elkies28.K28Q041.datum161.translatedRoot Elkies28.K28Q041.datum162.translatedRoot
    Elkies28.K28Q041.datum160.exponent Elkies28.K28Q041.datum161.exponent Elkies28.K28Q041.datum162.exponent
    Elkies28.K28Q041.datum160.root Elkies28.K28Q041.datum161.root Elkies28.K28Q041.datum162.root
    33977 33978 33979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum160 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum160 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum161 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum161 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum162 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum162 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum162 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139306) =
      [(33977, 2), (33978, 2), (33979, 2)])

/-- Fully split scalar CSR row 139307, above 403309. -/
theorem row_139307 : ordinaryPi (FullData.A.row (139307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 403309) := ⟨Elkies28.K28Q041.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139307 : Fin 149155) 403309
    Elkies28.K28Q041.datum164.translatedRoot Elkies28.K28Q041.datum165.translatedRoot Elkies28.K28Q041.datum166.translatedRoot
    Elkies28.K28Q041.datum164.exponent Elkies28.K28Q041.datum165.exponent Elkies28.K28Q041.datum166.exponent
    Elkies28.K28Q041.datum164.root Elkies28.K28Q041.datum165.root Elkies28.K28Q041.datum166.root
    33981 33982 33983
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum164 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum164 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum165 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum165 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum166 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum166 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33983, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139307) =
      [(33981, 2), (33982, 2), (33983, 2)])

/-- Fully split scalar CSR row 139308, above 403549. -/
theorem row_139308 : ordinaryPi (FullData.A.row (139308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 403549) := ⟨Elkies28.K28Q041.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139308 : Fin 149155) 403549
    Elkies28.K28Q041.datum174.translatedRoot Elkies28.K28Q041.datum175.translatedRoot Elkies28.K28Q041.datum176.translatedRoot
    Elkies28.K28Q041.datum174.exponent Elkies28.K28Q041.datum175.exponent Elkies28.K28Q041.datum176.exponent
    Elkies28.K28Q041.datum174.root Elkies28.K28Q041.datum175.root Elkies28.K28Q041.datum176.root
    33991 33992 33993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum174 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum174 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum175 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum175 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum176 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum176 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139308) =
      [(33991, 2), (33992, 2), (33993, 2)])

/-- Fully split scalar CSR row 139309, above 403553. -/
theorem row_139309 : ordinaryPi (FullData.A.row (139309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 403553) := ⟨Elkies28.K28Q041.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139309 : Fin 149155) 403553
    Elkies28.K28Q041.datum177.translatedRoot Elkies28.K28Q041.datum178.translatedRoot Elkies28.K28Q041.datum179.translatedRoot
    Elkies28.K28Q041.datum177.exponent Elkies28.K28Q041.datum178.exponent Elkies28.K28Q041.datum179.exponent
    Elkies28.K28Q041.datum177.root Elkies28.K28Q041.datum178.root Elkies28.K28Q041.datum179.root
    33994 33995 33996
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum177 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum177 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum177 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum178 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum178 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum179 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum179 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33996, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139309) =
      [(33994, 2), (33995, 2), (33996, 2)])

/-- Fully split scalar CSR row 139310, above 403591. -/
theorem row_139310 : ordinaryPi (FullData.A.row (139310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 403591) := ⟨Elkies28.K28Q041.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139310 : Fin 149155) 403591
    Elkies28.K28Q041.datum180.translatedRoot Elkies28.K28Q041.datum181.translatedRoot Elkies28.K28Q041.datum182.translatedRoot
    Elkies28.K28Q041.datum180.exponent Elkies28.K28Q041.datum181.exponent Elkies28.K28Q041.datum182.exponent
    Elkies28.K28Q041.datum180.root Elkies28.K28Q041.datum181.root Elkies28.K28Q041.datum182.root
    33997 33998 33999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum180 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum180 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum181 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum181 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum182 ∈ Elkies28.K28C169.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum182 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139310) =
      [(33997, 2), (33998, 2), (33999, 2)])

/-- Fully split scalar CSR row 139311, above 403607. -/
theorem row_139311 : ordinaryPi (FullData.A.row (139311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 403607) := ⟨Elkies28.K28Q041.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139311 : Fin 149155) 403607
    Elkies28.K28Q041.datum183.translatedRoot Elkies28.K28Q041.datum184.translatedRoot Elkies28.K28Q041.datum185.translatedRoot
    Elkies28.K28Q041.datum183.exponent Elkies28.K28Q041.datum184.exponent Elkies28.K28Q041.datum185.exponent
    Elkies28.K28Q041.datum183.root Elkies28.K28Q041.datum184.root Elkies28.K28Q041.datum185.root
    34000 34001 34002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum183 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum183 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum184 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum184 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum184 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum185 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum185 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum185 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139311) =
      [(34000, 2), (34001, 2), (34002, 2)])

/-- Fully split scalar CSR row 139312, above 403757. -/
theorem row_139312 : ordinaryPi (FullData.A.row (139312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 403757) := ⟨Elkies28.K28Q041.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139312 : Fin 149155) 403757
    Elkies28.K28Q041.datum192.translatedRoot Elkies28.K28Q041.datum193.translatedRoot Elkies28.K28Q041.datum194.translatedRoot
    Elkies28.K28Q041.datum192.exponent Elkies28.K28Q041.datum193.exponent Elkies28.K28Q041.datum194.exponent
    Elkies28.K28Q041.datum192.root Elkies28.K28Q041.datum193.root Elkies28.K28Q041.datum194.root
    34009 34010 34011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum192 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum192 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum192 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum193 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum193 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum194 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum194 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139312) =
      [(34009, 2), (34010, 2), (34011, 2)])

/-- Fully split scalar CSR row 139313, above 403889. -/
theorem row_139313 : ordinaryPi (FullData.A.row (139313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 403889) := ⟨Elkies28.K28Q041.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139313 : Fin 149155) 403889
    Elkies28.K28Q041.datum201.translatedRoot Elkies28.K28Q041.datum202.translatedRoot Elkies28.K28Q041.datum203.translatedRoot
    Elkies28.K28Q041.datum201.exponent Elkies28.K28Q041.datum202.exponent Elkies28.K28Q041.datum203.exponent
    Elkies28.K28Q041.datum201.root Elkies28.K28Q041.datum202.root Elkies28.K28Q041.datum203.root
    34018 34019 34020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum201 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum201 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum202 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum202 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum203 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum203 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139313) =
      [(34018, 2), (34019, 2), (34020, 2)])

/-- Fully split scalar CSR row 139314, above 403933. -/
theorem row_139314 : ordinaryPi (FullData.A.row (139314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 403933) := ⟨Elkies28.K28Q041.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139314 : Fin 149155) 403933
    Elkies28.K28Q041.datum204.translatedRoot Elkies28.K28Q041.datum205.translatedRoot Elkies28.K28Q041.datum206.translatedRoot
    Elkies28.K28Q041.datum204.exponent Elkies28.K28Q041.datum205.exponent Elkies28.K28Q041.datum206.exponent
    Elkies28.K28Q041.datum204.root Elkies28.K28Q041.datum205.root Elkies28.K28Q041.datum206.root
    34021 34022 34023
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum204 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum204 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum204 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum205 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum205 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum206 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum206 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34023, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139314) =
      [(34021, 2), (34022, 2), (34023, 2)])

/-- Fully split scalar CSR row 139315, above 404029. -/
theorem row_139315 : ordinaryPi (FullData.A.row (139315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404029) := ⟨Elkies28.K28Q041.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139315 : Fin 149155) 404029
    Elkies28.K28Q041.datum213.translatedRoot Elkies28.K28Q041.datum214.translatedRoot Elkies28.K28Q041.datum215.translatedRoot
    Elkies28.K28Q041.datum213.exponent Elkies28.K28Q041.datum214.exponent Elkies28.K28Q041.datum215.exponent
    Elkies28.K28Q041.datum213.root Elkies28.K28Q041.datum214.root Elkies28.K28Q041.datum215.root
    34030 34031 34032
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum213 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum213 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum214 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum214 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum215 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum215 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34032, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139315) =
      [(34030, 2), (34031, 2), (34032, 2)])

/-- Fully split scalar CSR row 139316, above 404177. -/
theorem row_139316 : ordinaryPi (FullData.A.row (139316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404177) := ⟨Elkies28.K28Q041.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139316 : Fin 149155) 404177
    Elkies28.K28Q041.datum220.translatedRoot Elkies28.K28Q041.datum221.translatedRoot Elkies28.K28Q041.datum222.translatedRoot
    Elkies28.K28Q041.datum220.exponent Elkies28.K28Q041.datum221.exponent Elkies28.K28Q041.datum222.exponent
    Elkies28.K28Q041.datum220.root Elkies28.K28Q041.datum221.root Elkies28.K28Q041.datum222.root
    34037 34038 34039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum220 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum220 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum221 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum221 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum222 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum222 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139316) =
      [(34037, 2), (34038, 2), (34039, 2)])

/-- Fully split scalar CSR row 139317, above 404189. -/
theorem row_139317 : ordinaryPi (FullData.A.row (139317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404189) := ⟨Elkies28.K28Q041.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139317 : Fin 149155) 404189
    Elkies28.K28Q041.datum223.translatedRoot Elkies28.K28Q041.datum224.translatedRoot Elkies28.K28Q041.datum225.translatedRoot
    Elkies28.K28Q041.datum223.exponent Elkies28.K28Q041.datum224.exponent Elkies28.K28Q041.datum225.exponent
    Elkies28.K28Q041.datum223.root Elkies28.K28Q041.datum224.root Elkies28.K28Q041.datum225.root
    34040 34041 34042
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum223 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum223 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum224 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum224 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum225 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum225 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34042, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139317) =
      [(34040, 2), (34041, 2), (34042, 2)])

/-- Fully split scalar CSR row 139318, above 404249. -/
theorem row_139318 : ordinaryPi (FullData.A.row (139318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404249) := ⟨Elkies28.K28Q041.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139318 : Fin 149155) 404249
    Elkies28.K28Q041.datum228.translatedRoot Elkies28.K28Q041.datum229.translatedRoot Elkies28.K28Q041.datum230.translatedRoot
    Elkies28.K28Q041.datum228.exponent Elkies28.K28Q041.datum229.exponent Elkies28.K28Q041.datum230.exponent
    Elkies28.K28Q041.datum228.root Elkies28.K28Q041.datum229.root Elkies28.K28Q041.datum230.root
    34045 34046 34047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum228 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum228 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum229 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum229 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum230 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum230 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum230 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139318) =
      [(34045, 2), (34046, 2), (34047, 2)])

/-- Fully split scalar CSR row 139319, above 404309. -/
theorem row_139319 : ordinaryPi (FullData.A.row (139319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404309) := ⟨Elkies28.K28Q041.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139319 : Fin 149155) 404309
    Elkies28.K28Q041.datum234.translatedRoot Elkies28.K28Q041.datum235.translatedRoot Elkies28.K28Q041.datum236.translatedRoot
    Elkies28.K28Q041.datum234.exponent Elkies28.K28Q041.datum235.exponent Elkies28.K28Q041.datum236.exponent
    Elkies28.K28Q041.datum234.root Elkies28.K28Q041.datum235.root Elkies28.K28Q041.datum236.root
    34051 34052 34053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum234 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum234 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum235 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum235 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum236 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum236 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139319) =
      [(34051, 2), (34052, 2), (34053, 2)])

/-- Fully split scalar CSR row 139320, above 404357. -/
theorem row_139320 : ordinaryPi (FullData.A.row (139320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404357) := ⟨Elkies28.K28Q041.datum238.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139320 : Fin 149155) 404357
    Elkies28.K28Q041.datum238.translatedRoot Elkies28.K28Q041.datum239.translatedRoot Elkies28.K28Q041.datum240.translatedRoot
    Elkies28.K28Q041.datum238.exponent Elkies28.K28Q041.datum239.exponent Elkies28.K28Q041.datum240.exponent
    Elkies28.K28Q041.datum238.root Elkies28.K28Q041.datum239.root Elkies28.K28Q041.datum240.root
    34055 34056 34057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum238 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum238 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum238 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum239 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum239 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum239 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum240 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum240 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum240 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139320) =
      [(34055, 2), (34056, 2), (34057, 2)])

/-- Fully split scalar CSR row 139321, above 404489. -/
theorem row_139321 : ordinaryPi (FullData.A.row (139321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404489) := ⟨Elkies28.K28Q041.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139321 : Fin 149155) 404489
    Elkies28.K28Q041.datum245.translatedRoot Elkies28.K28Q041.datum246.translatedRoot Elkies28.K28Q041.datum247.translatedRoot
    Elkies28.K28Q041.datum245.exponent Elkies28.K28Q041.datum246.exponent Elkies28.K28Q041.datum247.exponent
    Elkies28.K28Q041.datum245.root Elkies28.K28Q041.datum246.root Elkies28.K28Q041.datum247.root
    34062 34063 34064
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum245 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum245 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum246 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum246 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum247 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum247 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum247 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34064, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139321) =
      [(34062, 2), (34063, 2), (34064, 2)])

/-- Fully split scalar CSR row 139322, above 404513. -/
theorem row_139322 : ordinaryPi (FullData.A.row (139322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404513) := ⟨Elkies28.K28Q041.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139322 : Fin 149155) 404513
    Elkies28.K28Q041.datum249.translatedRoot Elkies28.K28Q041.datum250.translatedRoot Elkies28.K28Q041.datum251.translatedRoot
    Elkies28.K28Q041.datum249.exponent Elkies28.K28Q041.datum250.exponent Elkies28.K28Q041.datum251.exponent
    Elkies28.K28Q041.datum249.root Elkies28.K28Q041.datum250.root Elkies28.K28Q041.datum251.root
    34066 34067 34068
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum249 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum249 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum249 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum250 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum250 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum251 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum251 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34068, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139322) =
      [(34066, 2), (34067, 2), (34068, 2)])

/-- Fully split scalar CSR row 139323, above 404533. -/
theorem row_139323 : ordinaryPi (FullData.A.row (139323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404533) := ⟨Elkies28.K28Q041.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139323 : Fin 149155) 404533
    Elkies28.K28Q041.datum253.translatedRoot Elkies28.K28Q041.datum254.translatedRoot Elkies28.K28Q041.datum255.translatedRoot
    Elkies28.K28Q041.datum253.exponent Elkies28.K28Q041.datum254.exponent Elkies28.K28Q041.datum255.exponent
    Elkies28.K28Q041.datum253.root Elkies28.K28Q041.datum254.root Elkies28.K28Q041.datum255.root
    34070 34071 34072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum253 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum253 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum254 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum254 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum255 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum255 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139323) =
      [(34070, 2), (34071, 2), (34072, 2)])

/-- Fully split scalar CSR row 139324, above 404539. -/
theorem row_139324 : ordinaryPi (FullData.A.row (139324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404539) := ⟨Elkies28.K28Q041.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139324 : Fin 149155) 404539
    Elkies28.K28Q041.datum256.translatedRoot Elkies28.K28Q041.datum257.translatedRoot Elkies28.K28Q041.datum258.translatedRoot
    Elkies28.K28Q041.datum256.exponent Elkies28.K28Q041.datum257.exponent Elkies28.K28Q041.datum258.exponent
    Elkies28.K28Q041.datum256.root Elkies28.K28Q041.datum257.root Elkies28.K28Q041.datum258.root
    34073 34074 34075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum256 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum256 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum257 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum257 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum258 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum258 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139324) =
      [(34073, 2), (34074, 2), (34075, 2)])

/-- Fully split scalar CSR row 139325, above 404671. -/
theorem row_139325 : ordinaryPi (FullData.A.row (139325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404671) := ⟨Elkies28.K28Q041.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139325 : Fin 149155) 404671
    Elkies28.K28Q041.datum260.translatedRoot Elkies28.K28Q041.datum261.translatedRoot Elkies28.K28Q041.datum262.translatedRoot
    Elkies28.K28Q041.datum260.exponent Elkies28.K28Q041.datum261.exponent Elkies28.K28Q041.datum262.exponent
    Elkies28.K28Q041.datum260.root Elkies28.K28Q041.datum261.root Elkies28.K28Q041.datum262.root
    34077 34078 34079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum260 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum260 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum261 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum261 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum262 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum262 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum262 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139325) =
      [(34077, 2), (34078, 2), (34079, 2)])

/-- Fully split scalar CSR row 139326, above 404779. -/
theorem row_139326 : ordinaryPi (FullData.A.row (139326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404779) := ⟨Elkies28.K28Q041.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139326 : Fin 149155) 404779
    Elkies28.K28Q041.datum264.translatedRoot Elkies28.K28Q041.datum265.translatedRoot Elkies28.K28Q041.datum266.translatedRoot
    Elkies28.K28Q041.datum264.exponent Elkies28.K28Q041.datum265.exponent Elkies28.K28Q041.datum266.exponent
    Elkies28.K28Q041.datum264.root Elkies28.K28Q041.datum265.root Elkies28.K28Q041.datum266.root
    34081 34082 34083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum264 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum264 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum265 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum265 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum266 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum266 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139326) =
      [(34081, 2), (34082, 2), (34083, 2)])

/-- Fully split scalar CSR row 139327, above 404959. -/
theorem row_139327 : ordinaryPi (FullData.A.row (139327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404959) := ⟨Elkies28.K28Q041.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139327 : Fin 149155) 404959
    Elkies28.K28Q041.datum273.translatedRoot Elkies28.K28Q041.datum274.translatedRoot Elkies28.K28Q041.datum275.translatedRoot
    Elkies28.K28Q041.datum273.exponent Elkies28.K28Q041.datum274.exponent Elkies28.K28Q041.datum275.exponent
    Elkies28.K28Q041.datum273.root Elkies28.K28Q041.datum274.root Elkies28.K28Q041.datum275.root
    34090 34091 34092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum273 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum273 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum274 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum274 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum275 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum275 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum275 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139327) =
      [(34090, 2), (34091, 2), (34092, 2)])

/-- Fully split scalar CSR row 139328, above 404981. -/
theorem row_139328 : ordinaryPi (FullData.A.row (139328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 404981) := ⟨Elkies28.K28Q041.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139328 : Fin 149155) 404981
    Elkies28.K28Q041.datum277.translatedRoot Elkies28.K28Q041.datum278.translatedRoot Elkies28.K28Q041.datum279.translatedRoot
    Elkies28.K28Q041.datum277.exponent Elkies28.K28Q041.datum278.exponent Elkies28.K28Q041.datum279.exponent
    Elkies28.K28Q041.datum277.root Elkies28.K28Q041.datum278.root Elkies28.K28Q041.datum279.root
    34094 34095 34096
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum277 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum277 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum278 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum278 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum279 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum279 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34096, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139328) =
      [(34094, 2), (34095, 2), (34096, 2)])

/-- Fully split scalar CSR row 139329, above 405073. -/
theorem row_139329 : ordinaryPi (FullData.A.row (139329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 405073) := ⟨Elkies28.K28Q041.datum285.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139329 : Fin 149155) 405073
    Elkies28.K28Q041.datum285.translatedRoot Elkies28.K28Q041.datum286.translatedRoot Elkies28.K28Q041.datum287.translatedRoot
    Elkies28.K28Q041.datum285.exponent Elkies28.K28Q041.datum286.exponent Elkies28.K28Q041.datum287.exponent
    Elkies28.K28Q041.datum285.root Elkies28.K28Q041.datum286.root Elkies28.K28Q041.datum287.root
    34102 34103 34104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum285 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum285 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum285 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum286 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum286 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum287 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum287 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum287 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139329) =
      [(34102, 2), (34103, 2), (34104, 2)])

/-- Fully split scalar CSR row 139330, above 405211. -/
theorem row_139330 : ordinaryPi (FullData.A.row (139330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 405211) := ⟨Elkies28.K28Q041.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139330 : Fin 149155) 405211
    Elkies28.K28Q041.datum292.translatedRoot Elkies28.K28Q041.datum293.translatedRoot Elkies28.K28Q041.datum294.translatedRoot
    Elkies28.K28Q041.datum292.exponent Elkies28.K28Q041.datum293.exponent Elkies28.K28Q041.datum294.exponent
    Elkies28.K28Q041.datum292.root Elkies28.K28Q041.datum293.root Elkies28.K28Q041.datum294.root
    34109 34110 34111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum292 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum292 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum293 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum293 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum294 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum294 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139330) =
      [(34109, 2), (34110, 2), (34111, 2)])

/-- Fully split scalar CSR row 139331, above 405487. -/
theorem row_139331 : ordinaryPi (FullData.A.row (139331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 405487) := ⟨Elkies28.K28Q041.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139331 : Fin 149155) 405487
    Elkies28.K28Q041.datum308.translatedRoot Elkies28.K28Q041.datum309.translatedRoot Elkies28.K28Q041.datum310.translatedRoot
    Elkies28.K28Q041.datum308.exponent Elkies28.K28Q041.datum309.exponent Elkies28.K28Q041.datum310.exponent
    Elkies28.K28Q041.datum308.root Elkies28.K28Q041.datum309.root Elkies28.K28Q041.datum310.root
    34125 34126 34127
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum308 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum308 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum309 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum309 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum310 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum310 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34127, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139331) =
      [(34125, 2), (34126, 2), (34127, 2)])

/-- Fully split scalar CSR row 139332, above 405599. -/
theorem row_139332 : ordinaryPi (FullData.A.row (139332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 405599) := ⟨Elkies28.K28Q041.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139332 : Fin 149155) 405599
    Elkies28.K28Q041.datum315.translatedRoot Elkies28.K28Q041.datum316.translatedRoot Elkies28.K28Q041.datum317.translatedRoot
    Elkies28.K28Q041.datum315.exponent Elkies28.K28Q041.datum316.exponent Elkies28.K28Q041.datum317.exponent
    Elkies28.K28Q041.datum315.root Elkies28.K28Q041.datum316.root Elkies28.K28Q041.datum317.root
    34132 34133 34134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum315 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum315 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum316 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum316 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum316 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum317 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum317 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139332) =
      [(34132, 2), (34133, 2), (34134, 2)])

/-- Fully split scalar CSR row 139333, above 405611. -/
theorem row_139333 : ordinaryPi (FullData.A.row (139333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 405611) := ⟨Elkies28.K28Q041.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139333 : Fin 149155) 405611
    Elkies28.K28Q041.datum318.translatedRoot Elkies28.K28Q041.datum319.translatedRoot Elkies28.K28Q041.datum320.translatedRoot
    Elkies28.K28Q041.datum318.exponent Elkies28.K28Q041.datum319.exponent Elkies28.K28Q041.datum320.exponent
    Elkies28.K28Q041.datum318.root Elkies28.K28Q041.datum319.root Elkies28.K28Q041.datum320.root
    34135 34136 34137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum318 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum318 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum319 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum319 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum320 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum320 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum320 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139333) =
      [(34135, 2), (34136, 2), (34137, 2)])

/-- Fully split scalar CSR row 139334, above 405677. -/
theorem row_139334 : ordinaryPi (FullData.A.row (139334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 405677) := ⟨Elkies28.K28Q041.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139334 : Fin 149155) 405677
    Elkies28.K28Q041.datum324.translatedRoot Elkies28.K28Q041.datum325.translatedRoot Elkies28.K28Q041.datum326.translatedRoot
    Elkies28.K28Q041.datum324.exponent Elkies28.K28Q041.datum325.exponent Elkies28.K28Q041.datum326.exponent
    Elkies28.K28Q041.datum324.root Elkies28.K28Q041.datum325.root Elkies28.K28Q041.datum326.root
    34141 34142 34143
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum324 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum324 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum325 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum325 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum326 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum326 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum326 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34143, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139334) =
      [(34141, 2), (34142, 2), (34143, 2)])

/-- Fully split scalar CSR row 139335, above 405679. -/
theorem row_139335 : ordinaryPi (FullData.A.row (139335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 405679) := ⟨Elkies28.K28Q041.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139335 : Fin 149155) 405679
    Elkies28.K28Q041.datum327.translatedRoot Elkies28.K28Q041.datum328.translatedRoot Elkies28.K28Q041.datum329.translatedRoot
    Elkies28.K28Q041.datum327.exponent Elkies28.K28Q041.datum328.exponent Elkies28.K28Q041.datum329.exponent
    Elkies28.K28Q041.datum327.root Elkies28.K28Q041.datum328.root Elkies28.K28Q041.datum329.root
    34144 34145 34146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum327 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum327 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum327 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum328 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum328 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum329 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum329 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139335) =
      [(34144, 2), (34145, 2), (34146, 2)])

/-- Fully split scalar CSR row 139336, above 405701. -/
theorem row_139336 : ordinaryPi (FullData.A.row (139336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 405701) := ⟨Elkies28.K28Q041.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139336 : Fin 149155) 405701
    Elkies28.K28Q041.datum332.translatedRoot Elkies28.K28Q041.datum333.translatedRoot Elkies28.K28Q041.datum334.translatedRoot
    Elkies28.K28Q041.datum332.exponent Elkies28.K28Q041.datum333.exponent Elkies28.K28Q041.datum334.exponent
    Elkies28.K28Q041.datum332.root Elkies28.K28Q041.datum333.root Elkies28.K28Q041.datum334.root
    34149 34150 34151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum332 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum332 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum333 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum333 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum334 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum334 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139336) =
      [(34149, 2), (34150, 2), (34151, 2)])

/-- Fully split scalar CSR row 139337, above 405703. -/
theorem row_139337 : ordinaryPi (FullData.A.row (139337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 405703) := ⟨Elkies28.K28Q041.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139337 : Fin 149155) 405703
    Elkies28.K28Q041.datum335.translatedRoot Elkies28.K28Q041.datum336.translatedRoot Elkies28.K28Q041.datum337.translatedRoot
    Elkies28.K28Q041.datum335.exponent Elkies28.K28Q041.datum336.exponent Elkies28.K28Q041.datum337.exponent
    Elkies28.K28Q041.datum335.root Elkies28.K28Q041.datum336.root Elkies28.K28Q041.datum337.root
    34152 34153 34154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum335 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum335 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum336 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum336 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum337 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum337 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139337) =
      [(34152, 2), (34153, 2), (34154, 2)])

/-- Fully split scalar CSR row 139338, above 405709. -/
theorem row_139338 : ordinaryPi (FullData.A.row (139338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 405709) := ⟨Elkies28.K28Q041.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139338 : Fin 149155) 405709
    Elkies28.K28Q041.datum338.translatedRoot Elkies28.K28Q041.datum339.translatedRoot Elkies28.K28Q041.datum340.translatedRoot
    Elkies28.K28Q041.datum338.exponent Elkies28.K28Q041.datum339.exponent Elkies28.K28Q041.datum340.exponent
    Elkies28.K28Q041.datum338.root Elkies28.K28Q041.datum339.root Elkies28.K28Q041.datum340.root
    34155 34156 34157
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum338 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum338 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum339 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum339 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum339 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum340 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum340 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34157, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139338) =
      [(34155, 2), (34156, 2), (34157, 2)])

/-- Fully split scalar CSR row 139339, above 405799. -/
theorem row_139339 : ordinaryPi (FullData.A.row (139339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 405799) := ⟨Elkies28.K28Q041.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139339 : Fin 149155) 405799
    Elkies28.K28Q041.datum343.translatedRoot Elkies28.K28Q041.datum344.translatedRoot Elkies28.K28Q041.datum345.translatedRoot
    Elkies28.K28Q041.datum343.exponent Elkies28.K28Q041.datum344.exponent Elkies28.K28Q041.datum345.exponent
    Elkies28.K28Q041.datum343.root Elkies28.K28Q041.datum344.root Elkies28.K28Q041.datum345.root
    34160 34161 34162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum343 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum343 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum344 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum344 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum345 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum345 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139339) =
      [(34160, 2), (34161, 2), (34162, 2)])

/-- Fully split scalar CSR row 139340, above 405871. -/
theorem row_139340 : ordinaryPi (FullData.A.row (139340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 405871) := ⟨Elkies28.K28Q041.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139340 : Fin 149155) 405871
    Elkies28.K28Q041.datum347.translatedRoot Elkies28.K28Q041.datum348.translatedRoot Elkies28.K28Q041.datum349.translatedRoot
    Elkies28.K28Q041.datum347.exponent Elkies28.K28Q041.datum348.exponent Elkies28.K28Q041.datum349.exponent
    Elkies28.K28Q041.datum347.root Elkies28.K28Q041.datum348.root Elkies28.K28Q041.datum349.root
    34164 34165 34166
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum347 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum347 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum348 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum348 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum349 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum349 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34166, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139340) =
      [(34164, 2), (34165, 2), (34166, 2)])

/-- Fully split scalar CSR row 139341, above 405901. -/
theorem row_139341 : ordinaryPi (FullData.A.row (139341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 405901) := ⟨Elkies28.K28Q041.datum351.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139341 : Fin 149155) 405901
    Elkies28.K28Q041.datum351.translatedRoot Elkies28.K28Q041.datum352.translatedRoot Elkies28.K28Q041.datum353.translatedRoot
    Elkies28.K28Q041.datum351.exponent Elkies28.K28Q041.datum352.exponent Elkies28.K28Q041.datum353.exponent
    Elkies28.K28Q041.datum351.root Elkies28.K28Q041.datum352.root Elkies28.K28Q041.datum353.root
    34168 34169 34170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum351 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum351 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum352 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum352 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum353 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum353 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum353 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139341) =
      [(34168, 2), (34169, 2), (34170, 2)])

/-- Fully split scalar CSR row 139342, above 406013. -/
theorem row_139342 : ordinaryPi (FullData.A.row (139342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406013) := ⟨Elkies28.K28Q041.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139342 : Fin 149155) 406013
    Elkies28.K28Q041.datum359.translatedRoot Elkies28.K28Q041.datum360.translatedRoot Elkies28.K28Q041.datum361.translatedRoot
    Elkies28.K28Q041.datum359.exponent Elkies28.K28Q041.datum360.exponent Elkies28.K28Q041.datum361.exponent
    Elkies28.K28Q041.datum359.root Elkies28.K28Q041.datum360.root Elkies28.K28Q041.datum361.root
    34176 34177 34178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum359 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum359 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum360 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum360 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum361 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum361 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139342) =
      [(34176, 2), (34177, 2), (34178, 2)])

/-- Fully split scalar CSR row 139343, above 406073. -/
theorem row_139343 : ordinaryPi (FullData.A.row (139343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406073) := ⟨Elkies28.K28Q041.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139343 : Fin 149155) 406073
    Elkies28.K28Q041.datum364.translatedRoot Elkies28.K28Q041.datum365.translatedRoot Elkies28.K28Q041.datum366.translatedRoot
    Elkies28.K28Q041.datum364.exponent Elkies28.K28Q041.datum365.exponent Elkies28.K28Q041.datum366.exponent
    Elkies28.K28Q041.datum364.root Elkies28.K28Q041.datum365.root Elkies28.K28Q041.datum366.root
    34181 34182 34183
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum364 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum364 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum364 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum365 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum365 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum365 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum366 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum366 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum366 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34183, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139343) =
      [(34181, 2), (34182, 2), (34183, 2)])

/-- Fully split scalar CSR row 139344, above 406171. -/
theorem row_139344 : ordinaryPi (FullData.A.row (139344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406171) := ⟨Elkies28.K28Q041.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139344 : Fin 149155) 406171
    Elkies28.K28Q041.datum371.translatedRoot Elkies28.K28Q041.datum372.translatedRoot Elkies28.K28Q041.datum373.translatedRoot
    Elkies28.K28Q041.datum371.exponent Elkies28.K28Q041.datum372.exponent Elkies28.K28Q041.datum373.exponent
    Elkies28.K28Q041.datum371.root Elkies28.K28Q041.datum372.root Elkies28.K28Q041.datum373.root
    34188 34189 34190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum371 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum371 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum372 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum372 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum373 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum373 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139344) =
      [(34188, 2), (34189, 2), (34190, 2)])

/-- Fully split scalar CSR row 139345, above 406183. -/
theorem row_139345 : ordinaryPi (FullData.A.row (139345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406183) := ⟨Elkies28.K28Q041.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139345 : Fin 149155) 406183
    Elkies28.K28Q041.datum374.translatedRoot Elkies28.K28Q041.datum375.translatedRoot Elkies28.K28Q041.datum376.translatedRoot
    Elkies28.K28Q041.datum374.exponent Elkies28.K28Q041.datum375.exponent Elkies28.K28Q041.datum376.exponent
    Elkies28.K28Q041.datum374.root Elkies28.K28Q041.datum375.root Elkies28.K28Q041.datum376.root
    34191 34192 34193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum374 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum374 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum374 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum375 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum375 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum376 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum376 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139345) =
      [(34191, 2), (34192, 2), (34193, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
