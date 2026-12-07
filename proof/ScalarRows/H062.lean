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
/-- Fully split scalar CSR row 139846, above 443407. -/
theorem row_139846 : ordinaryPi (FullData.A.row (139846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 443407) := ⟨Elkies28.K28Q049.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139846 : Fin 149155) 443407
    Elkies28.K28Q049.datum131.translatedRoot Elkies28.K28Q049.datum132.translatedRoot Elkies28.K28Q049.datum133.translatedRoot
    Elkies28.K28Q049.datum131.exponent Elkies28.K28Q049.datum132.exponent Elkies28.K28Q049.datum133.exponent
    Elkies28.K28Q049.datum131.root Elkies28.K28Q049.datum132.root Elkies28.K28Q049.datum133.root
    37148 37149 37150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum131 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum131 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum131 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum132 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum132 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum132 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum133 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum133 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum133 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139846) =
      [(37148, 2), (37149, 2), (37150, 2)])

/-- Fully split scalar CSR row 139847, above 443561. -/
theorem row_139847 : ordinaryPi (FullData.A.row (139847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 443561) := ⟨Elkies28.K28Q049.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139847 : Fin 149155) 443561
    Elkies28.K28Q049.datum144.translatedRoot Elkies28.K28Q049.datum145.translatedRoot Elkies28.K28Q049.datum146.translatedRoot
    Elkies28.K28Q049.datum144.exponent Elkies28.K28Q049.datum145.exponent Elkies28.K28Q049.datum146.exponent
    Elkies28.K28Q049.datum144.root Elkies28.K28Q049.datum145.root Elkies28.K28Q049.datum146.root
    37161 37162 37163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum144 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum144 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum144 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum145 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum145 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum146 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum146 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139847) =
      [(37161, 2), (37162, 2), (37163, 2)])

/-- Fully split scalar CSR row 139848, above 443701. -/
theorem row_139848 : ordinaryPi (FullData.A.row (139848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 443701) := ⟨Elkies28.K28Q049.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139848 : Fin 149155) 443701
    Elkies28.K28Q049.datum154.translatedRoot Elkies28.K28Q049.datum155.translatedRoot Elkies28.K28Q049.datum156.translatedRoot
    Elkies28.K28Q049.datum154.exponent Elkies28.K28Q049.datum155.exponent Elkies28.K28Q049.datum156.exponent
    Elkies28.K28Q049.datum154.root Elkies28.K28Q049.datum155.root Elkies28.K28Q049.datum156.root
    37171 37172 37173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum154 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum154 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum155 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum155 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum156 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum156 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum156 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139848) =
      [(37171, 2), (37172, 2), (37173, 2)])

/-- Fully split scalar CSR row 139849, above 443759. -/
theorem row_139849 : ordinaryPi (FullData.A.row (139849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 443759) := ⟨Elkies28.K28Q049.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139849 : Fin 149155) 443759
    Elkies28.K28Q049.datum159.translatedRoot Elkies28.K28Q049.datum160.translatedRoot Elkies28.K28Q049.datum161.translatedRoot
    Elkies28.K28Q049.datum159.exponent Elkies28.K28Q049.datum160.exponent Elkies28.K28Q049.datum161.exponent
    Elkies28.K28Q049.datum159.root Elkies28.K28Q049.datum160.root Elkies28.K28Q049.datum161.root
    37176 37177 37178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum159 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum159 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum160 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum160 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum161 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum161 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139849) =
      [(37176, 2), (37177, 2), (37178, 2)])

/-- Fully split scalar CSR row 139850, above 443851. -/
theorem row_139850 : ordinaryPi (FullData.A.row (139850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 443851) := ⟨Elkies28.K28Q049.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139850 : Fin 149155) 443851
    Elkies28.K28Q049.datum164.translatedRoot Elkies28.K28Q049.datum165.translatedRoot Elkies28.K28Q049.datum166.translatedRoot
    Elkies28.K28Q049.datum164.exponent Elkies28.K28Q049.datum165.exponent Elkies28.K28Q049.datum166.exponent
    Elkies28.K28Q049.datum164.root Elkies28.K28Q049.datum165.root Elkies28.K28Q049.datum166.root
    37181 37182 37183
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum164 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum164 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum165 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum165 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum166 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum166 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37183, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139850) =
      [(37181, 2), (37182, 2), (37183, 2)])

/-- Fully split scalar CSR row 139851, above 443867. -/
theorem row_139851 : ordinaryPi (FullData.A.row (139851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 443867) := ⟨Elkies28.K28Q049.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139851 : Fin 149155) 443867
    Elkies28.K28Q049.datum167.translatedRoot Elkies28.K28Q049.datum168.translatedRoot Elkies28.K28Q049.datum169.translatedRoot
    Elkies28.K28Q049.datum167.exponent Elkies28.K28Q049.datum168.exponent Elkies28.K28Q049.datum169.exponent
    Elkies28.K28Q049.datum167.root Elkies28.K28Q049.datum168.root Elkies28.K28Q049.datum169.root
    37184 37185 37186
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum167 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum167 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum167 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum168 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum168 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum168 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum169 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum169 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37186, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139851) =
      [(37184, 2), (37185, 2), (37186, 2)])

/-- Fully split scalar CSR row 139852, above 444121. -/
theorem row_139852 : ordinaryPi (FullData.A.row (139852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444121) := ⟨Elkies28.K28Q049.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139852 : Fin 149155) 444121
    Elkies28.K28Q049.datum182.translatedRoot Elkies28.K28Q049.datum183.translatedRoot Elkies28.K28Q049.datum184.translatedRoot
    Elkies28.K28Q049.datum182.exponent Elkies28.K28Q049.datum183.exponent Elkies28.K28Q049.datum184.exponent
    Elkies28.K28Q049.datum182.root Elkies28.K28Q049.datum183.root Elkies28.K28Q049.datum184.root
    37199 37200 37201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum182 ∈ Elkies28.K28C185.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum182 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum183 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum183 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum184 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum184 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum184 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139852) =
      [(37199, 2), (37200, 2), (37201, 2)])

/-- Fully split scalar CSR row 139853, above 444151. -/
theorem row_139853 : ordinaryPi (FullData.A.row (139853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444151) := ⟨Elkies28.K28Q049.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139853 : Fin 149155) 444151
    Elkies28.K28Q049.datum186.translatedRoot Elkies28.K28Q049.datum187.translatedRoot Elkies28.K28Q049.datum188.translatedRoot
    Elkies28.K28Q049.datum186.exponent Elkies28.K28Q049.datum187.exponent Elkies28.K28Q049.datum188.exponent
    Elkies28.K28Q049.datum186.root Elkies28.K28Q049.datum187.root Elkies28.K28Q049.datum188.root
    37203 37204 37205
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum186 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum186 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum186 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum187 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum187 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum187 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum188 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum188 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum188 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37205, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139853) =
      [(37203, 2), (37204, 2), (37205, 2)])

/-- Fully split scalar CSR row 139854, above 444167. -/
theorem row_139854 : ordinaryPi (FullData.A.row (139854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444167) := ⟨Elkies28.K28Q049.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139854 : Fin 149155) 444167
    Elkies28.K28Q049.datum189.translatedRoot Elkies28.K28Q049.datum190.translatedRoot Elkies28.K28Q049.datum191.translatedRoot
    Elkies28.K28Q049.datum189.exponent Elkies28.K28Q049.datum190.exponent Elkies28.K28Q049.datum191.exponent
    Elkies28.K28Q049.datum189.root Elkies28.K28Q049.datum190.root Elkies28.K28Q049.datum191.root
    37206 37207 37208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum189 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum189 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum190 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum190 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum191 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum191 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum191 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139854) =
      [(37206, 2), (37207, 2), (37208, 2)])

/-- Fully split scalar CSR row 139855, above 444289. -/
theorem row_139855 : ordinaryPi (FullData.A.row (139855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444289) := ⟨Elkies28.K28Q049.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139855 : Fin 149155) 444289
    Elkies28.K28Q049.datum199.translatedRoot Elkies28.K28Q049.datum200.translatedRoot Elkies28.K28Q049.datum201.translatedRoot
    Elkies28.K28Q049.datum199.exponent Elkies28.K28Q049.datum200.exponent Elkies28.K28Q049.datum201.exponent
    Elkies28.K28Q049.datum199.root Elkies28.K28Q049.datum200.root Elkies28.K28Q049.datum201.root
    37216 37217 37218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum199 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum199 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum200 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum200 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum201 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum201 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139855) =
      [(37216, 2), (37217, 2), (37218, 2)])

/-- Fully split scalar CSR row 139856, above 444293. -/
theorem row_139856 : ordinaryPi (FullData.A.row (139856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444293) := ⟨Elkies28.K28Q049.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139856 : Fin 149155) 444293
    Elkies28.K28Q049.datum202.translatedRoot Elkies28.K28Q049.datum203.translatedRoot Elkies28.K28Q049.datum204.translatedRoot
    Elkies28.K28Q049.datum202.exponent Elkies28.K28Q049.datum203.exponent Elkies28.K28Q049.datum204.exponent
    Elkies28.K28Q049.datum202.root Elkies28.K28Q049.datum203.root Elkies28.K28Q049.datum204.root
    37219 37220 37221
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum202 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum202 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum203 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum203 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum204 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum204 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum204 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37221, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139856) =
      [(37219, 2), (37220, 2), (37221, 2)])

/-- Fully split scalar CSR row 139857, above 444421. -/
theorem row_139857 : ordinaryPi (FullData.A.row (139857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444421) := ⟨Elkies28.K28Q049.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139857 : Fin 149155) 444421
    Elkies28.K28Q049.datum209.translatedRoot Elkies28.K28Q049.datum210.translatedRoot Elkies28.K28Q049.datum211.translatedRoot
    Elkies28.K28Q049.datum209.exponent Elkies28.K28Q049.datum210.exponent Elkies28.K28Q049.datum211.exponent
    Elkies28.K28Q049.datum209.root Elkies28.K28Q049.datum210.root Elkies28.K28Q049.datum211.root
    37226 37227 37228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum209 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum209 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum209 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum210 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum210 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum211 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum211 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139857) =
      [(37226, 2), (37227, 2), (37228, 2)])

/-- Fully split scalar CSR row 139858, above 444449. -/
theorem row_139858 : ordinaryPi (FullData.A.row (139858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444449) := ⟨Elkies28.K28Q049.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139858 : Fin 149155) 444449
    Elkies28.K28Q049.datum213.translatedRoot Elkies28.K28Q049.datum214.translatedRoot Elkies28.K28Q049.datum215.translatedRoot
    Elkies28.K28Q049.datum213.exponent Elkies28.K28Q049.datum214.exponent Elkies28.K28Q049.datum215.exponent
    Elkies28.K28Q049.datum213.root Elkies28.K28Q049.datum214.root Elkies28.K28Q049.datum215.root
    37230 37231 37232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum213 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum213 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum214 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum214 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum215 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum215 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139858) =
      [(37230, 2), (37231, 2), (37232, 2)])

/-- Fully split scalar CSR row 139859, above 444523. -/
theorem row_139859 : ordinaryPi (FullData.A.row (139859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444523) := ⟨Elkies28.K28Q049.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139859 : Fin 149155) 444523
    Elkies28.K28Q049.datum217.translatedRoot Elkies28.K28Q049.datum218.translatedRoot Elkies28.K28Q049.datum219.translatedRoot
    Elkies28.K28Q049.datum217.exponent Elkies28.K28Q049.datum218.exponent Elkies28.K28Q049.datum219.exponent
    Elkies28.K28Q049.datum217.root Elkies28.K28Q049.datum218.root Elkies28.K28Q049.datum219.root
    37234 37235 37236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum217 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum217 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum218 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum218 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum219 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum219 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139859) =
      [(37234, 2), (37235, 2), (37236, 2)])

/-- Fully split scalar CSR row 139860, above 444539. -/
theorem row_139860 : ordinaryPi (FullData.A.row (139860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444539) := ⟨Elkies28.K28Q049.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139860 : Fin 149155) 444539
    Elkies28.K28Q049.datum221.translatedRoot Elkies28.K28Q049.datum222.translatedRoot Elkies28.K28Q049.datum223.translatedRoot
    Elkies28.K28Q049.datum221.exponent Elkies28.K28Q049.datum222.exponent Elkies28.K28Q049.datum223.exponent
    Elkies28.K28Q049.datum221.root Elkies28.K28Q049.datum222.root Elkies28.K28Q049.datum223.root
    37238 37239 37240
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum221 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum221 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum222 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum222 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum223 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum223 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37240, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139860) =
      [(37238, 2), (37239, 2), (37240, 2)])

/-- Fully split scalar CSR row 139861, above 444767. -/
theorem row_139861 : ordinaryPi (FullData.A.row (139861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444767) := ⟨Elkies28.K28Q049.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139861 : Fin 149155) 444767
    Elkies28.K28Q049.datum230.translatedRoot Elkies28.K28Q049.datum231.translatedRoot Elkies28.K28Q049.datum232.translatedRoot
    Elkies28.K28Q049.datum230.exponent Elkies28.K28Q049.datum231.exponent Elkies28.K28Q049.datum232.exponent
    Elkies28.K28Q049.datum230.root Elkies28.K28Q049.datum231.root Elkies28.K28Q049.datum232.root
    37247 37248 37249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum230 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum230 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum230 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum231 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum231 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum231 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum232 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum232 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139861) =
      [(37247, 2), (37248, 2), (37249, 2)])

/-- Fully split scalar CSR row 139862, above 444793. -/
theorem row_139862 : ordinaryPi (FullData.A.row (139862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444793) := ⟨Elkies28.K28Q049.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139862 : Fin 149155) 444793
    Elkies28.K28Q049.datum234.translatedRoot Elkies28.K28Q049.datum235.translatedRoot Elkies28.K28Q049.datum236.translatedRoot
    Elkies28.K28Q049.datum234.exponent Elkies28.K28Q049.datum235.exponent Elkies28.K28Q049.datum236.exponent
    Elkies28.K28Q049.datum234.root Elkies28.K28Q049.datum235.root Elkies28.K28Q049.datum236.root
    37251 37252 37253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum234 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum234 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum235 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum235 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum236 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum236 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139862) =
      [(37251, 2), (37252, 2), (37253, 2)])

/-- Fully split scalar CSR row 139863, above 444877. -/
theorem row_139863 : ordinaryPi (FullData.A.row (139863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444877) := ⟨Elkies28.K28Q049.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139863 : Fin 149155) 444877
    Elkies28.K28Q049.datum242.translatedRoot Elkies28.K28Q049.datum243.translatedRoot Elkies28.K28Q049.datum244.translatedRoot
    Elkies28.K28Q049.datum242.exponent Elkies28.K28Q049.datum243.exponent Elkies28.K28Q049.datum244.exponent
    Elkies28.K28Q049.datum242.root Elkies28.K28Q049.datum243.root Elkies28.K28Q049.datum244.root
    37259 37260 37261
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum242 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum242 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum243 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum243 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum244 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum244 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37261, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139863) =
      [(37259, 2), (37260, 2), (37261, 2)])

/-- Fully split scalar CSR row 139864, above 444971. -/
theorem row_139864 : ordinaryPi (FullData.A.row (139864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444971) := ⟨Elkies28.K28Q049.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139864 : Fin 149155) 444971
    Elkies28.K28Q049.datum253.translatedRoot Elkies28.K28Q049.datum254.translatedRoot Elkies28.K28Q049.datum255.translatedRoot
    Elkies28.K28Q049.datum253.exponent Elkies28.K28Q049.datum254.exponent Elkies28.K28Q049.datum255.exponent
    Elkies28.K28Q049.datum253.root Elkies28.K28Q049.datum254.root Elkies28.K28Q049.datum255.root
    37270 37271 37272
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum253 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum253 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum254 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum254 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum255 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum255 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37272, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139864) =
      [(37270, 2), (37271, 2), (37272, 2)])

/-- Fully split scalar CSR row 139865, above 444979. -/
theorem row_139865 : ordinaryPi (FullData.A.row (139865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 444979) := ⟨Elkies28.K28Q049.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139865 : Fin 149155) 444979
    Elkies28.K28Q049.datum256.translatedRoot Elkies28.K28Q049.datum257.translatedRoot Elkies28.K28Q049.datum258.translatedRoot
    Elkies28.K28Q049.datum256.exponent Elkies28.K28Q049.datum257.exponent Elkies28.K28Q049.datum258.exponent
    Elkies28.K28Q049.datum256.root Elkies28.K28Q049.datum257.root Elkies28.K28Q049.datum258.root
    37273 37274 37275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum256 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum256 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum257 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum257 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum258 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum258 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139865) =
      [(37273, 2), (37274, 2), (37275, 2)])

/-- Fully split scalar CSR row 139866, above 445069. -/
theorem row_139866 : ordinaryPi (FullData.A.row (139866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 445069) := ⟨Elkies28.K28Q049.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139866 : Fin 149155) 445069
    Elkies28.K28Q049.datum262.translatedRoot Elkies28.K28Q049.datum263.translatedRoot Elkies28.K28Q049.datum264.translatedRoot
    Elkies28.K28Q049.datum262.exponent Elkies28.K28Q049.datum263.exponent Elkies28.K28Q049.datum264.exponent
    Elkies28.K28Q049.datum262.root Elkies28.K28Q049.datum263.root Elkies28.K28Q049.datum264.root
    37279 37280 37281
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum262 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum262 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum262 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum263 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum263 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum263 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum264 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum264 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37281, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139866) =
      [(37279, 2), (37280, 2), (37281, 2)])

/-- Fully split scalar CSR row 139867, above 445169. -/
theorem row_139867 : ordinaryPi (FullData.A.row (139867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 445169) := ⟨Elkies28.K28Q049.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139867 : Fin 149155) 445169
    Elkies28.K28Q049.datum271.translatedRoot Elkies28.K28Q049.datum272.translatedRoot Elkies28.K28Q049.datum273.translatedRoot
    Elkies28.K28Q049.datum271.exponent Elkies28.K28Q049.datum272.exponent Elkies28.K28Q049.datum273.exponent
    Elkies28.K28Q049.datum271.root Elkies28.K28Q049.datum272.root Elkies28.K28Q049.datum273.root
    37288 37289 37290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum271 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum271 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum272 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum272 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum273 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum273 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139867) =
      [(37288, 2), (37289, 2), (37290, 2)])

/-- Fully split scalar CSR row 139868, above 445199. -/
theorem row_139868 : ordinaryPi (FullData.A.row (139868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 445199) := ⟨Elkies28.K28Q049.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139868 : Fin 149155) 445199
    Elkies28.K28Q049.datum274.translatedRoot Elkies28.K28Q049.datum275.translatedRoot Elkies28.K28Q049.datum276.translatedRoot
    Elkies28.K28Q049.datum274.exponent Elkies28.K28Q049.datum275.exponent Elkies28.K28Q049.datum276.exponent
    Elkies28.K28Q049.datum274.root Elkies28.K28Q049.datum275.root Elkies28.K28Q049.datum276.root
    37291 37292 37293
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum274 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum274 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum275 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum275 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum275 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum276 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum276 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum276 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37293, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139868) =
      [(37291, 2), (37292, 2), (37293, 2)])

/-- Fully split scalar CSR row 139869, above 445567. -/
theorem row_139869 : ordinaryPi (FullData.A.row (139869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 445567) := ⟨Elkies28.K28Q049.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139869 : Fin 149155) 445567
    Elkies28.K28Q049.datum289.translatedRoot Elkies28.K28Q049.datum290.translatedRoot Elkies28.K28Q049.datum291.translatedRoot
    Elkies28.K28Q049.datum289.exponent Elkies28.K28Q049.datum290.exponent Elkies28.K28Q049.datum291.exponent
    Elkies28.K28Q049.datum289.root Elkies28.K28Q049.datum290.root Elkies28.K28Q049.datum291.root
    37306 37307 37308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum289 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum289 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum289 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum290 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum290 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum290 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum291 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum291 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139869) =
      [(37306, 2), (37307, 2), (37308, 2)])

/-- Fully split scalar CSR row 139870, above 445589. -/
theorem row_139870 : ordinaryPi (FullData.A.row (139870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 445589) := ⟨Elkies28.K28Q049.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139870 : Fin 149155) 445589
    Elkies28.K28Q049.datum293.translatedRoot Elkies28.K28Q049.datum294.translatedRoot Elkies28.K28Q049.datum295.translatedRoot
    Elkies28.K28Q049.datum293.exponent Elkies28.K28Q049.datum294.exponent Elkies28.K28Q049.datum295.exponent
    Elkies28.K28Q049.datum293.root Elkies28.K28Q049.datum294.root Elkies28.K28Q049.datum295.root
    37310 37311 37312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum293 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum293 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum294 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum294 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum295 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum295 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum295 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139870) =
      [(37310, 2), (37311, 2), (37312, 2)])

/-- Fully split scalar CSR row 139871, above 445853. -/
theorem row_139871 : ordinaryPi (FullData.A.row (139871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 445853) := ⟨Elkies28.K28Q049.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139871 : Fin 149155) 445853
    Elkies28.K28Q049.datum304.translatedRoot Elkies28.K28Q049.datum305.translatedRoot Elkies28.K28Q049.datum306.translatedRoot
    Elkies28.K28Q049.datum304.exponent Elkies28.K28Q049.datum305.exponent Elkies28.K28Q049.datum306.exponent
    Elkies28.K28Q049.datum304.root Elkies28.K28Q049.datum305.root Elkies28.K28Q049.datum306.root
    37321 37322 37323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum304 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum304 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum305 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum305 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum306 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum306 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139871) =
      [(37321, 2), (37322, 2), (37323, 2)])

/-- Fully split scalar CSR row 139872, above 445877. -/
theorem row_139872 : ordinaryPi (FullData.A.row (139872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 445877) := ⟨Elkies28.K28Q049.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139872 : Fin 149155) 445877
    Elkies28.K28Q049.datum308.translatedRoot Elkies28.K28Q049.datum309.translatedRoot Elkies28.K28Q049.datum310.translatedRoot
    Elkies28.K28Q049.datum308.exponent Elkies28.K28Q049.datum309.exponent Elkies28.K28Q049.datum310.exponent
    Elkies28.K28Q049.datum308.root Elkies28.K28Q049.datum309.root Elkies28.K28Q049.datum310.root
    37325 37326 37327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum308 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum308 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum309 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum309 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum310 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum310 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139872) =
      [(37325, 2), (37326, 2), (37327, 2)])

/-- Fully split scalar CSR row 139873, above 445883. -/
theorem row_139873 : ordinaryPi (FullData.A.row (139873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 445883) := ⟨Elkies28.K28Q049.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139873 : Fin 149155) 445883
    Elkies28.K28Q049.datum311.translatedRoot Elkies28.K28Q049.datum312.translatedRoot Elkies28.K28Q049.datum313.translatedRoot
    Elkies28.K28Q049.datum311.exponent Elkies28.K28Q049.datum312.exponent Elkies28.K28Q049.datum313.exponent
    Elkies28.K28Q049.datum311.root Elkies28.K28Q049.datum312.root Elkies28.K28Q049.datum313.root
    37328 37329 37330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum311 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum311 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum311 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum312 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum312 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum312 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum313 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum313 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum313 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139873) =
      [(37328, 2), (37329, 2), (37330, 2)])

/-- Fully split scalar CSR row 139874, above 446087. -/
theorem row_139874 : ordinaryPi (FullData.A.row (139874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446087) := ⟨Elkies28.K28Q049.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139874 : Fin 149155) 446087
    Elkies28.K28Q049.datum321.translatedRoot Elkies28.K28Q049.datum322.translatedRoot Elkies28.K28Q049.datum323.translatedRoot
    Elkies28.K28Q049.datum321.exponent Elkies28.K28Q049.datum322.exponent Elkies28.K28Q049.datum323.exponent
    Elkies28.K28Q049.datum321.root Elkies28.K28Q049.datum322.root Elkies28.K28Q049.datum323.root
    37338 37339 37340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum321 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum321 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum322 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum322 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum323 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum323 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139874) =
      [(37338, 2), (37339, 2), (37340, 2)])

/-- Fully split scalar CSR row 139875, above 446191. -/
theorem row_139875 : ordinaryPi (FullData.A.row (139875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446191) := ⟨Elkies28.K28Q049.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139875 : Fin 149155) 446191
    Elkies28.K28Q049.datum328.translatedRoot Elkies28.K28Q049.datum329.translatedRoot Elkies28.K28Q049.datum330.translatedRoot
    Elkies28.K28Q049.datum328.exponent Elkies28.K28Q049.datum329.exponent Elkies28.K28Q049.datum330.exponent
    Elkies28.K28Q049.datum328.root Elkies28.K28Q049.datum329.root Elkies28.K28Q049.datum330.root
    37345 37346 37347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum328 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum328 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum329 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum329 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum330 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum330 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139875) =
      [(37345, 2), (37346, 2), (37347, 2)])

/-- Fully split scalar CSR row 139876, above 446293. -/
theorem row_139876 : ordinaryPi (FullData.A.row (139876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446293) := ⟨Elkies28.K28Q049.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139876 : Fin 149155) 446293
    Elkies28.K28Q049.datum335.translatedRoot Elkies28.K28Q049.datum336.translatedRoot Elkies28.K28Q049.datum337.translatedRoot
    Elkies28.K28Q049.datum335.exponent Elkies28.K28Q049.datum336.exponent Elkies28.K28Q049.datum337.exponent
    Elkies28.K28Q049.datum335.root Elkies28.K28Q049.datum336.root Elkies28.K28Q049.datum337.root
    37352 37353 37354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum335 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum335 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum336 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum336 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum337 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum337 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139876) =
      [(37352, 2), (37353, 2), (37354, 2)])

/-- Fully split scalar CSR row 139877, above 446309. -/
theorem row_139877 : ordinaryPi (FullData.A.row (139877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446309) := ⟨Elkies28.K28Q049.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139877 : Fin 149155) 446309
    Elkies28.K28Q049.datum338.translatedRoot Elkies28.K28Q049.datum339.translatedRoot Elkies28.K28Q049.datum340.translatedRoot
    Elkies28.K28Q049.datum338.exponent Elkies28.K28Q049.datum339.exponent Elkies28.K28Q049.datum340.exponent
    Elkies28.K28Q049.datum338.root Elkies28.K28Q049.datum339.root Elkies28.K28Q049.datum340.root
    37355 37356 37357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum338 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum338 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum339 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum339 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum339 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum340 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum340 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139877) =
      [(37355, 2), (37356, 2), (37357, 2)])

/-- Fully split scalar CSR row 139878, above 446333. -/
theorem row_139878 : ordinaryPi (FullData.A.row (139878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446333) := ⟨Elkies28.K28Q049.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139878 : Fin 149155) 446333
    Elkies28.K28Q049.datum341.translatedRoot Elkies28.K28Q049.datum342.translatedRoot Elkies28.K28Q049.datum343.translatedRoot
    Elkies28.K28Q049.datum341.exponent Elkies28.K28Q049.datum342.exponent Elkies28.K28Q049.datum343.exponent
    Elkies28.K28Q049.datum341.root Elkies28.K28Q049.datum342.root Elkies28.K28Q049.datum343.root
    37358 37359 37360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum341 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum341 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum341 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum342 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum342 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum343 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum343 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139878) =
      [(37358, 2), (37359, 2), (37360, 2)])

/-- Fully split scalar CSR row 139879, above 446417. -/
theorem row_139879 : ordinaryPi (FullData.A.row (139879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446417) := ⟨Elkies28.K28Q049.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139879 : Fin 149155) 446417
    Elkies28.K28Q049.datum348.translatedRoot Elkies28.K28Q049.datum349.translatedRoot Elkies28.K28Q049.datum350.translatedRoot
    Elkies28.K28Q049.datum348.exponent Elkies28.K28Q049.datum349.exponent Elkies28.K28Q049.datum350.exponent
    Elkies28.K28Q049.datum348.root Elkies28.K28Q049.datum349.root Elkies28.K28Q049.datum350.root
    37365 37366 37367
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum348 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum348 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum349 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum349 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum350 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum350 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37367, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139879) =
      [(37365, 2), (37366, 2), (37367, 2)])

/-- Fully split scalar CSR row 139880, above 446477. -/
theorem row_139880 : ordinaryPi (FullData.A.row (139880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446477) := ⟨Elkies28.K28Q049.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139880 : Fin 149155) 446477
    Elkies28.K28Q049.datum352.translatedRoot Elkies28.K28Q049.datum353.translatedRoot Elkies28.K28Q049.datum354.translatedRoot
    Elkies28.K28Q049.datum352.exponent Elkies28.K28Q049.datum353.exponent Elkies28.K28Q049.datum354.exponent
    Elkies28.K28Q049.datum352.root Elkies28.K28Q049.datum353.root Elkies28.K28Q049.datum354.root
    37369 37370 37371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum352 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum352 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum353 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum353 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum353 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum354 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum354 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139880) =
      [(37369, 2), (37370, 2), (37371, 2)])

/-- Fully split scalar CSR row 139881, above 446533. -/
theorem row_139881 : ordinaryPi (FullData.A.row (139881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446533) := ⟨Elkies28.K28Q049.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139881 : Fin 149155) 446533
    Elkies28.K28Q049.datum356.translatedRoot Elkies28.K28Q049.datum357.translatedRoot Elkies28.K28Q049.datum358.translatedRoot
    Elkies28.K28Q049.datum356.exponent Elkies28.K28Q049.datum357.exponent Elkies28.K28Q049.datum358.exponent
    Elkies28.K28Q049.datum356.root Elkies28.K28Q049.datum357.root Elkies28.K28Q049.datum358.root
    37373 37374 37375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum356 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum356 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum357 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum357 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum358 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum358 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum358 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139881) =
      [(37373, 2), (37374, 2), (37375, 2)])

/-- Fully split scalar CSR row 139882, above 446561. -/
theorem row_139882 : ordinaryPi (FullData.A.row (139882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446561) := ⟨Elkies28.K28Q049.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139882 : Fin 149155) 446561
    Elkies28.K28Q049.datum359.translatedRoot Elkies28.K28Q049.datum360.translatedRoot Elkies28.K28Q049.datum361.translatedRoot
    Elkies28.K28Q049.datum359.exponent Elkies28.K28Q049.datum360.exponent Elkies28.K28Q049.datum361.exponent
    Elkies28.K28Q049.datum359.root Elkies28.K28Q049.datum360.root Elkies28.K28Q049.datum361.root
    37376 37377 37378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum359 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum359 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum360 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum360 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum361 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum361 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139882) =
      [(37376, 2), (37377, 2), (37378, 2)])

/-- Fully split scalar CSR row 139883, above 446597. -/
theorem row_139883 : ordinaryPi (FullData.A.row (139883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446597) := ⟨Elkies28.K28Q049.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139883 : Fin 149155) 446597
    Elkies28.K28Q049.datum363.translatedRoot Elkies28.K28Q049.datum364.translatedRoot Elkies28.K28Q049.datum365.translatedRoot
    Elkies28.K28Q049.datum363.exponent Elkies28.K28Q049.datum364.exponent Elkies28.K28Q049.datum365.exponent
    Elkies28.K28Q049.datum363.root Elkies28.K28Q049.datum364.root Elkies28.K28Q049.datum365.root
    37380 37381 37382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum363 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum363 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum364 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum364 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum364 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum365 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum365 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum365 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139883) =
      [(37380, 2), (37381, 2), (37382, 2)])

/-- Fully split scalar CSR row 139884, above 446717. -/
theorem row_139884 : ordinaryPi (FullData.A.row (139884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446717) := ⟨Elkies28.K28Q049.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139884 : Fin 149155) 446717
    Elkies28.K28Q049.datum371.translatedRoot Elkies28.K28Q049.datum372.translatedRoot Elkies28.K28Q049.datum373.translatedRoot
    Elkies28.K28Q049.datum371.exponent Elkies28.K28Q049.datum372.exponent Elkies28.K28Q049.datum373.exponent
    Elkies28.K28Q049.datum371.root Elkies28.K28Q049.datum372.root Elkies28.K28Q049.datum373.root
    37388 37389 37390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum371 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum371 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum372 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum372 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum373 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum373 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139884) =
      [(37388, 2), (37389, 2), (37390, 2)])

/-- Fully split scalar CSR row 139885, above 446767. -/
theorem row_139885 : ordinaryPi (FullData.A.row (139885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446767) := ⟨Elkies28.K28Q049.datum377.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139885 : Fin 149155) 446767
    Elkies28.K28Q049.datum377.translatedRoot Elkies28.K28Q049.datum378.translatedRoot Elkies28.K28Q049.datum379.translatedRoot
    Elkies28.K28Q049.datum377.exponent Elkies28.K28Q049.datum378.exponent Elkies28.K28Q049.datum379.exponent
    Elkies28.K28Q049.datum377.root Elkies28.K28Q049.datum378.root Elkies28.K28Q049.datum379.root
    37394 37395 37396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum377 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum377 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum377 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum378 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum378 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum379 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum379 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum379 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139885) =
      [(37394, 2), (37395, 2), (37396, 2)])

/-- Fully split scalar CSR row 139886, above 446773. -/
theorem row_139886 : ordinaryPi (FullData.A.row (139886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446773) := ⟨Elkies28.K28Q049.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139886 : Fin 149155) 446773
    Elkies28.K28Q049.datum380.translatedRoot Elkies28.K28Q049.datum381.translatedRoot Elkies28.K28Q049.datum382.translatedRoot
    Elkies28.K28Q049.datum380.exponent Elkies28.K28Q049.datum381.exponent Elkies28.K28Q049.datum382.exponent
    Elkies28.K28Q049.datum380.root Elkies28.K28Q049.datum381.root Elkies28.K28Q049.datum382.root
    37397 37398 37399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum380 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum380 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum381 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum381 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum382 ∈ Elkies28.K28C186.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum382 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139886) =
      [(37397, 2), (37398, 2), (37399, 2)])

/-- Fully split scalar CSR row 139887, above 446863. -/
theorem row_139887 : ordinaryPi (FullData.A.row (139887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 446863) := ⟨Elkies28.K28Q049.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139887 : Fin 149155) 446863
    Elkies28.K28Q049.datum386.translatedRoot Elkies28.K28Q049.datum387.translatedRoot Elkies28.K28Q049.datum388.translatedRoot
    Elkies28.K28Q049.datum386.exponent Elkies28.K28Q049.datum387.exponent Elkies28.K28Q049.datum388.exponent
    Elkies28.K28Q049.datum386.root Elkies28.K28Q049.datum387.root Elkies28.K28Q049.datum388.root
    37403 37404 37405
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum386 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum386 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum387 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum387 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum388 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum388 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37405, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139887) =
      [(37403, 2), (37404, 2), (37405, 2)])

/-- Fully split scalar CSR row 139888, above 447197. -/
theorem row_139888 : ordinaryPi (FullData.A.row (139888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447197) := ⟨Elkies28.K28Q050.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139888 : Fin 149155) 447197
    Elkies28.K28Q050.datum004.translatedRoot Elkies28.K28Q050.datum005.translatedRoot Elkies28.K28Q050.datum006.translatedRoot
    Elkies28.K28Q050.datum004.exponent Elkies28.K28Q050.datum005.exponent Elkies28.K28Q050.datum006.exponent
    Elkies28.K28Q050.datum004.root Elkies28.K28Q050.datum005.root Elkies28.K28Q050.datum006.root
    37421 37422 37423
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum004 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum004 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum004 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum005 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum005 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum005 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum006 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum006 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37423, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139888) =
      [(37421, 2), (37422, 2), (37423, 2)])

/-- Fully split scalar CSR row 139889, above 447233. -/
theorem row_139889 : ordinaryPi (FullData.A.row (139889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447233) := ⟨Elkies28.K28Q050.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139889 : Fin 149155) 447233
    Elkies28.K28Q050.datum008.translatedRoot Elkies28.K28Q050.datum009.translatedRoot Elkies28.K28Q050.datum010.translatedRoot
    Elkies28.K28Q050.datum008.exponent Elkies28.K28Q050.datum009.exponent Elkies28.K28Q050.datum010.exponent
    Elkies28.K28Q050.datum008.root Elkies28.K28Q050.datum009.root Elkies28.K28Q050.datum010.root
    37425 37426 37427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum008 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum008 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum009 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum009 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum010 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum010 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum010 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139889) =
      [(37425, 2), (37426, 2), (37427, 2)])

/-- Fully split scalar CSR row 139890, above 447259. -/
theorem row_139890 : ordinaryPi (FullData.A.row (139890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447259) := ⟨Elkies28.K28Q050.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139890 : Fin 149155) 447259
    Elkies28.K28Q050.datum012.translatedRoot Elkies28.K28Q050.datum013.translatedRoot Elkies28.K28Q050.datum014.translatedRoot
    Elkies28.K28Q050.datum012.exponent Elkies28.K28Q050.datum013.exponent Elkies28.K28Q050.datum014.exponent
    Elkies28.K28Q050.datum012.root Elkies28.K28Q050.datum013.root Elkies28.K28Q050.datum014.root
    37429 37430 37431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum012 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum012 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum013 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum013 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum014 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum014 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139890) =
      [(37429, 2), (37430, 2), (37431, 2)])

/-- Fully split scalar CSR row 139891, above 447353. -/
theorem row_139891 : ordinaryPi (FullData.A.row (139891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447353) := ⟨Elkies28.K28Q050.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139891 : Fin 149155) 447353
    Elkies28.K28Q050.datum018.translatedRoot Elkies28.K28Q050.datum019.translatedRoot Elkies28.K28Q050.datum020.translatedRoot
    Elkies28.K28Q050.datum018.exponent Elkies28.K28Q050.datum019.exponent Elkies28.K28Q050.datum020.exponent
    Elkies28.K28Q050.datum018.root Elkies28.K28Q050.datum019.root Elkies28.K28Q050.datum020.root
    37435 37436 37437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum018 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum018 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum018 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum019 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum019 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum020 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum020 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139891) =
      [(37435, 2), (37436, 2), (37437, 2)])

/-- Fully split scalar CSR row 139892, above 447409. -/
theorem row_139892 : ordinaryPi (FullData.A.row (139892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447409) := ⟨Elkies28.K28Q050.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139892 : Fin 149155) 447409
    Elkies28.K28Q050.datum022.translatedRoot Elkies28.K28Q050.datum023.translatedRoot Elkies28.K28Q050.datum024.translatedRoot
    Elkies28.K28Q050.datum022.exponent Elkies28.K28Q050.datum023.exponent Elkies28.K28Q050.datum024.exponent
    Elkies28.K28Q050.datum022.root Elkies28.K28Q050.datum023.root Elkies28.K28Q050.datum024.root
    37439 37440 37441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum022 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum022 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum022 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum023 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum023 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum024 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum024 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139892) =
      [(37439, 2), (37440, 2), (37441, 2)])

/-- Fully split scalar CSR row 139893, above 447451. -/
theorem row_139893 : ordinaryPi (FullData.A.row (139893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447451) := ⟨Elkies28.K28Q050.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139893 : Fin 149155) 447451
    Elkies28.K28Q050.datum028.translatedRoot Elkies28.K28Q050.datum029.translatedRoot Elkies28.K28Q050.datum030.translatedRoot
    Elkies28.K28Q050.datum028.exponent Elkies28.K28Q050.datum029.exponent Elkies28.K28Q050.datum030.exponent
    Elkies28.K28Q050.datum028.root Elkies28.K28Q050.datum029.root Elkies28.K28Q050.datum030.root
    37445 37446 37447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum028 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum028 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum028 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum029 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum029 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum029 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum030 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum030 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum030 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139893) =
      [(37445, 2), (37446, 2), (37447, 2)])

/-- Fully split scalar CSR row 139894, above 447463. -/
theorem row_139894 : ordinaryPi (FullData.A.row (139894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447463) := ⟨Elkies28.K28Q050.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139894 : Fin 149155) 447463
    Elkies28.K28Q050.datum031.translatedRoot Elkies28.K28Q050.datum032.translatedRoot Elkies28.K28Q050.datum033.translatedRoot
    Elkies28.K28Q050.datum031.exponent Elkies28.K28Q050.datum032.exponent Elkies28.K28Q050.datum033.exponent
    Elkies28.K28Q050.datum031.root Elkies28.K28Q050.datum032.root Elkies28.K28Q050.datum033.root
    37448 37449 37450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum031 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum031 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum032 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum032 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum032 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum033 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum033 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum033 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139894) =
      [(37448, 2), (37449, 2), (37450, 2)])

/-- Fully split scalar CSR row 139895, above 447571. -/
theorem row_139895 : ordinaryPi (FullData.A.row (139895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447571) := ⟨Elkies28.K28Q050.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139895 : Fin 149155) 447571
    Elkies28.K28Q050.datum036.translatedRoot Elkies28.K28Q050.datum037.translatedRoot Elkies28.K28Q050.datum038.translatedRoot
    Elkies28.K28Q050.datum036.exponent Elkies28.K28Q050.datum037.exponent Elkies28.K28Q050.datum038.exponent
    Elkies28.K28Q050.datum036.root Elkies28.K28Q050.datum037.root Elkies28.K28Q050.datum038.root
    37453 37454 37455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum036 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum036 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum037 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum037 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum038 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum038 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139895) =
      [(37453, 2), (37454, 2), (37455, 2)])

/-- Fully split scalar CSR row 139896, above 447677. -/
theorem row_139896 : ordinaryPi (FullData.A.row (139896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447677) := ⟨Elkies28.K28Q050.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139896 : Fin 149155) 447677
    Elkies28.K28Q050.datum040.translatedRoot Elkies28.K28Q050.datum041.translatedRoot Elkies28.K28Q050.datum042.translatedRoot
    Elkies28.K28Q050.datum040.exponent Elkies28.K28Q050.datum041.exponent Elkies28.K28Q050.datum042.exponent
    Elkies28.K28Q050.datum040.root Elkies28.K28Q050.datum041.root Elkies28.K28Q050.datum042.root
    37457 37458 37459
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum040 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum040 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum040 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum041 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum041 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum041 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum042 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum042 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum042 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37459, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139896) =
      [(37457, 2), (37458, 2), (37459, 2)])

/-- Fully split scalar CSR row 139897, above 447817. -/
theorem row_139897 : ordinaryPi (FullData.A.row (139897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447817) := ⟨Elkies28.K28Q050.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139897 : Fin 149155) 447817
    Elkies28.K28Q050.datum047.translatedRoot Elkies28.K28Q050.datum048.translatedRoot Elkies28.K28Q050.datum049.translatedRoot
    Elkies28.K28Q050.datum047.exponent Elkies28.K28Q050.datum048.exponent Elkies28.K28Q050.datum049.exponent
    Elkies28.K28Q050.datum047.root Elkies28.K28Q050.datum048.root Elkies28.K28Q050.datum049.root
    37464 37465 37466
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum047 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum047 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum048 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum048 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum049 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum049 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum049 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37466, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139897) =
      [(37464, 2), (37465, 2), (37466, 2)])

/-- Fully split scalar CSR row 139898, above 447823. -/
theorem row_139898 : ordinaryPi (FullData.A.row (139898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447823) := ⟨Elkies28.K28Q050.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139898 : Fin 149155) 447823
    Elkies28.K28Q050.datum050.translatedRoot Elkies28.K28Q050.datum051.translatedRoot Elkies28.K28Q050.datum052.translatedRoot
    Elkies28.K28Q050.datum050.exponent Elkies28.K28Q050.datum051.exponent Elkies28.K28Q050.datum052.exponent
    Elkies28.K28Q050.datum050.root Elkies28.K28Q050.datum051.root Elkies28.K28Q050.datum052.root
    37467 37468 37469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum050 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum050 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum051 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum051 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum052 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum052 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139898) =
      [(37467, 2), (37468, 2), (37469, 2)])

/-- Fully split scalar CSR row 139899, above 447859. -/
theorem row_139899 : ordinaryPi (FullData.A.row (139899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447859) := ⟨Elkies28.K28Q050.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139899 : Fin 149155) 447859
    Elkies28.K28Q050.datum053.translatedRoot Elkies28.K28Q050.datum054.translatedRoot Elkies28.K28Q050.datum055.translatedRoot
    Elkies28.K28Q050.datum053.exponent Elkies28.K28Q050.datum054.exponent Elkies28.K28Q050.datum055.exponent
    Elkies28.K28Q050.datum053.root Elkies28.K28Q050.datum054.root Elkies28.K28Q050.datum055.root
    37470 37471 37472
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum053 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum053 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum053 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum054 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum054 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum055 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum055 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37472, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139899) =
      [(37470, 2), (37471, 2), (37472, 2)])

/-- Fully split scalar CSR row 139900, above 447907. -/
theorem row_139900 : ordinaryPi (FullData.A.row (139900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447907) := ⟨Elkies28.K28Q050.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139900 : Fin 149155) 447907
    Elkies28.K28Q050.datum058.translatedRoot Elkies28.K28Q050.datum059.translatedRoot Elkies28.K28Q050.datum060.translatedRoot
    Elkies28.K28Q050.datum058.exponent Elkies28.K28Q050.datum059.exponent Elkies28.K28Q050.datum060.exponent
    Elkies28.K28Q050.datum058.root Elkies28.K28Q050.datum059.root Elkies28.K28Q050.datum060.root
    37475 37476 37477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum058 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum058 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum059 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum059 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum060 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum060 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum060 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139900) =
      [(37475, 2), (37476, 2), (37477, 2)])

/-- Fully split scalar CSR row 139901, above 447943. -/
theorem row_139901 : ordinaryPi (FullData.A.row (139901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 447943) := ⟨Elkies28.K28Q050.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139901 : Fin 149155) 447943
    Elkies28.K28Q050.datum061.translatedRoot Elkies28.K28Q050.datum062.translatedRoot Elkies28.K28Q050.datum063.translatedRoot
    Elkies28.K28Q050.datum061.exponent Elkies28.K28Q050.datum062.exponent Elkies28.K28Q050.datum063.exponent
    Elkies28.K28Q050.datum061.root Elkies28.K28Q050.datum062.root Elkies28.K28Q050.datum063.root
    37478 37479 37480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum061 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum061 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum062 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum062 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum063 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum063 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139901) =
      [(37478, 2), (37479, 2), (37480, 2)])

/-- Fully split scalar CSR row 139902, above 448003. -/
theorem row_139902 : ordinaryPi (FullData.A.row (139902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 448003) := ⟨Elkies28.K28Q050.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139902 : Fin 149155) 448003
    Elkies28.K28Q050.datum066.translatedRoot Elkies28.K28Q050.datum067.translatedRoot Elkies28.K28Q050.datum068.translatedRoot
    Elkies28.K28Q050.datum066.exponent Elkies28.K28Q050.datum067.exponent Elkies28.K28Q050.datum068.exponent
    Elkies28.K28Q050.datum066.root Elkies28.K28Q050.datum067.root Elkies28.K28Q050.datum068.root
    37483 37484 37485
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum066 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum066 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum067 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum067 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum067 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum068 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum068 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37485, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139902) =
      [(37483, 2), (37484, 2), (37485, 2)])

/-- Fully split scalar CSR row 139903, above 448073. -/
theorem row_139903 : ordinaryPi (FullData.A.row (139903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 448073) := ⟨Elkies28.K28Q050.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139903 : Fin 149155) 448073
    Elkies28.K28Q050.datum073.translatedRoot Elkies28.K28Q050.datum074.translatedRoot Elkies28.K28Q050.datum075.translatedRoot
    Elkies28.K28Q050.datum073.exponent Elkies28.K28Q050.datum074.exponent Elkies28.K28Q050.datum075.exponent
    Elkies28.K28Q050.datum073.root Elkies28.K28Q050.datum074.root Elkies28.K28Q050.datum075.root
    37490 37491 37492
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum073 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum073 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum073 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum074 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum074 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum074 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum075 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum075 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37492, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139903) =
      [(37490, 2), (37491, 2), (37492, 2)])

/-- Fully split scalar CSR row 139904, above 448157. -/
theorem row_139904 : ordinaryPi (FullData.A.row (139904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 448157) := ⟨Elkies28.K28Q050.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139904 : Fin 149155) 448157
    Elkies28.K28Q050.datum077.translatedRoot Elkies28.K28Q050.datum078.translatedRoot Elkies28.K28Q050.datum079.translatedRoot
    Elkies28.K28Q050.datum077.exponent Elkies28.K28Q050.datum078.exponent Elkies28.K28Q050.datum079.exponent
    Elkies28.K28Q050.datum077.root Elkies28.K28Q050.datum078.root Elkies28.K28Q050.datum079.root
    37494 37495 37496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum077 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum077 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum078 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum078 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum079 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum079 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139904) =
      [(37494, 2), (37495, 2), (37496, 2)])

/-- Fully split scalar CSR row 139905, above 448193. -/
theorem row_139905 : ordinaryPi (FullData.A.row (139905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 448193) := ⟨Elkies28.K28Q050.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139905 : Fin 149155) 448193
    Elkies28.K28Q050.datum082.translatedRoot Elkies28.K28Q050.datum083.translatedRoot Elkies28.K28Q050.datum084.translatedRoot
    Elkies28.K28Q050.datum082.exponent Elkies28.K28Q050.datum083.exponent Elkies28.K28Q050.datum084.exponent
    Elkies28.K28Q050.datum082.root Elkies28.K28Q050.datum083.root Elkies28.K28Q050.datum084.root
    37499 37500 37501
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum082 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum082 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum082 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum083 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum083 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum084 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum084 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37501, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139905) =
      [(37499, 2), (37500, 2), (37501, 2)])

/-- Fully split scalar CSR row 139906, above 448199. -/
theorem row_139906 : ordinaryPi (FullData.A.row (139906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 448199) := ⟨Elkies28.K28Q050.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139906 : Fin 149155) 448199
    Elkies28.K28Q050.datum085.translatedRoot Elkies28.K28Q050.datum086.translatedRoot Elkies28.K28Q050.datum087.translatedRoot
    Elkies28.K28Q050.datum085.exponent Elkies28.K28Q050.datum086.exponent Elkies28.K28Q050.datum087.exponent
    Elkies28.K28Q050.datum085.root Elkies28.K28Q050.datum086.root Elkies28.K28Q050.datum087.root
    37502 37503 37504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum085 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum085 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum086 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum086 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum086 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum087 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum087 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum087 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139906) =
      [(37502, 2), (37503, 2), (37504, 2)])

/-- Fully split scalar CSR row 139907, above 448451. -/
theorem row_139907 : ordinaryPi (FullData.A.row (139907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 448451) := ⟨Elkies28.K28Q050.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139907 : Fin 149155) 448451
    Elkies28.K28Q050.datum094.translatedRoot Elkies28.K28Q050.datum095.translatedRoot Elkies28.K28Q050.datum096.translatedRoot
    Elkies28.K28Q050.datum094.exponent Elkies28.K28Q050.datum095.exponent Elkies28.K28Q050.datum096.exponent
    Elkies28.K28Q050.datum094.root Elkies28.K28Q050.datum095.root Elkies28.K28Q050.datum096.root
    37511 37512 37513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum094 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum094 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum095 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum095 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum096 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum096 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139907) =
      [(37511, 2), (37512, 2), (37513, 2)])

/-- Fully split scalar CSR row 139908, above 448807. -/
theorem row_139908 : ordinaryPi (FullData.A.row (139908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 448807) := ⟨Elkies28.K28Q050.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139908 : Fin 149155) 448807
    Elkies28.K28Q050.datum105.translatedRoot Elkies28.K28Q050.datum106.translatedRoot Elkies28.K28Q050.datum107.translatedRoot
    Elkies28.K28Q050.datum105.exponent Elkies28.K28Q050.datum106.exponent Elkies28.K28Q050.datum107.exponent
    Elkies28.K28Q050.datum105.root Elkies28.K28Q050.datum106.root Elkies28.K28Q050.datum107.root
    37522 37523 37524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum105 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum105 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum105 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum106 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum106 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum106 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum107 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum107 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum107 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139908) =
      [(37522, 2), (37523, 2), (37524, 2)])

/-- Fully split scalar CSR row 139909, above 448997. -/
theorem row_139909 : ordinaryPi (FullData.A.row (139909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 448997) := ⟨Elkies28.K28Q050.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139909 : Fin 149155) 448997
    Elkies28.K28Q050.datum117.translatedRoot Elkies28.K28Q050.datum118.translatedRoot Elkies28.K28Q050.datum119.translatedRoot
    Elkies28.K28Q050.datum117.exponent Elkies28.K28Q050.datum118.exponent Elkies28.K28Q050.datum119.exponent
    Elkies28.K28Q050.datum117.root Elkies28.K28Q050.datum118.root Elkies28.K28Q050.datum119.root
    37534 37535 37536
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum117 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum117 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum117 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum118 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum118 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum118 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum119 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum119 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum119 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37536, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139909) =
      [(37534, 2), (37535, 2), (37536, 2)])

/-- Fully split scalar CSR row 139910, above 449003. -/
theorem row_139910 : ordinaryPi (FullData.A.row (139910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449003) := ⟨Elkies28.K28Q050.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139910 : Fin 149155) 449003
    Elkies28.K28Q050.datum121.translatedRoot Elkies28.K28Q050.datum122.translatedRoot Elkies28.K28Q050.datum123.translatedRoot
    Elkies28.K28Q050.datum121.exponent Elkies28.K28Q050.datum122.exponent Elkies28.K28Q050.datum123.exponent
    Elkies28.K28Q050.datum121.root Elkies28.K28Q050.datum122.root Elkies28.K28Q050.datum123.root
    37538 37539 37540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum121 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum121 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum122 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum122 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum123 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum123 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139910) =
      [(37538, 2), (37539, 2), (37540, 2)])

/-- Fully split scalar CSR row 139911, above 449201. -/
theorem row_139911 : ordinaryPi (FullData.A.row (139911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449201) := ⟨Elkies28.K28Q050.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139911 : Fin 149155) 449201
    Elkies28.K28Q050.datum135.translatedRoot Elkies28.K28Q050.datum136.translatedRoot Elkies28.K28Q050.datum137.translatedRoot
    Elkies28.K28Q050.datum135.exponent Elkies28.K28Q050.datum136.exponent Elkies28.K28Q050.datum137.exponent
    Elkies28.K28Q050.datum135.root Elkies28.K28Q050.datum136.root Elkies28.K28Q050.datum137.root
    37552 37553 37554
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum135 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum135 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum136 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum136 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum137 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum137 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37554, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139911) =
      [(37552, 2), (37553, 2), (37554, 2)])

/-- Fully split scalar CSR row 139912, above 449269. -/
theorem row_139912 : ordinaryPi (FullData.A.row (139912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449269) := ⟨Elkies28.K28Q050.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139912 : Fin 149155) 449269
    Elkies28.K28Q050.datum141.translatedRoot Elkies28.K28Q050.datum142.translatedRoot Elkies28.K28Q050.datum143.translatedRoot
    Elkies28.K28Q050.datum141.exponent Elkies28.K28Q050.datum142.exponent Elkies28.K28Q050.datum143.exponent
    Elkies28.K28Q050.datum141.root Elkies28.K28Q050.datum142.root Elkies28.K28Q050.datum143.root
    37558 37559 37560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum141 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum141 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum142 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum142 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum143 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum143 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum143 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139912) =
      [(37558, 2), (37559, 2), (37560, 2)])

/-- Fully split scalar CSR row 139913, above 449287. -/
theorem row_139913 : ordinaryPi (FullData.A.row (139913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449287) := ⟨Elkies28.K28Q050.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139913 : Fin 149155) 449287
    Elkies28.K28Q050.datum144.translatedRoot Elkies28.K28Q050.datum145.translatedRoot Elkies28.K28Q050.datum146.translatedRoot
    Elkies28.K28Q050.datum144.exponent Elkies28.K28Q050.datum145.exponent Elkies28.K28Q050.datum146.exponent
    Elkies28.K28Q050.datum144.root Elkies28.K28Q050.datum145.root Elkies28.K28Q050.datum146.root
    37561 37562 37563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum144 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum144 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum144 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum145 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum145 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum146 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum146 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139913) =
      [(37561, 2), (37562, 2), (37563, 2)])

/-- Fully split scalar CSR row 139914, above 449353. -/
theorem row_139914 : ordinaryPi (FullData.A.row (139914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449353) := ⟨Elkies28.K28Q050.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139914 : Fin 149155) 449353
    Elkies28.K28Q050.datum148.translatedRoot Elkies28.K28Q050.datum149.translatedRoot Elkies28.K28Q050.datum150.translatedRoot
    Elkies28.K28Q050.datum148.exponent Elkies28.K28Q050.datum149.exponent Elkies28.K28Q050.datum150.exponent
    Elkies28.K28Q050.datum148.root Elkies28.K28Q050.datum149.root Elkies28.K28Q050.datum150.root
    37565 37566 37567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum148 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum148 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum149 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum149 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum150 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum150 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139914) =
      [(37565, 2), (37566, 2), (37567, 2)])

/-- Fully split scalar CSR row 139915, above 449437. -/
theorem row_139915 : ordinaryPi (FullData.A.row (139915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449437) := ⟨Elkies28.K28Q050.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139915 : Fin 149155) 449437
    Elkies28.K28Q050.datum156.translatedRoot Elkies28.K28Q050.datum157.translatedRoot Elkies28.K28Q050.datum158.translatedRoot
    Elkies28.K28Q050.datum156.exponent Elkies28.K28Q050.datum157.exponent Elkies28.K28Q050.datum158.exponent
    Elkies28.K28Q050.datum156.root Elkies28.K28Q050.datum157.root Elkies28.K28Q050.datum158.root
    37573 37574 37575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum156 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum156 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum156 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum157 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum157 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum157 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum158 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum158 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum158 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139915) =
      [(37573, 2), (37574, 2), (37575, 2)])

/-- Fully split scalar CSR row 139916, above 449549. -/
theorem row_139916 : ordinaryPi (FullData.A.row (139916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449549) := ⟨Elkies28.K28Q050.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139916 : Fin 149155) 449549
    Elkies28.K28Q050.datum163.translatedRoot Elkies28.K28Q050.datum164.translatedRoot Elkies28.K28Q050.datum165.translatedRoot
    Elkies28.K28Q050.datum163.exponent Elkies28.K28Q050.datum164.exponent Elkies28.K28Q050.datum165.exponent
    Elkies28.K28Q050.datum163.root Elkies28.K28Q050.datum164.root Elkies28.K28Q050.datum165.root
    37580 37581 37582
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum163 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum163 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum163 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum164 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum164 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum165 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum165 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37582, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139916) =
      [(37580, 2), (37581, 2), (37582, 2)])

/-- Fully split scalar CSR row 139917, above 449591. -/
theorem row_139917 : ordinaryPi (FullData.A.row (139917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449591) := ⟨Elkies28.K28Q050.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139917 : Fin 149155) 449591
    Elkies28.K28Q050.datum168.translatedRoot Elkies28.K28Q050.datum169.translatedRoot Elkies28.K28Q050.datum170.translatedRoot
    Elkies28.K28Q050.datum168.exponent Elkies28.K28Q050.datum169.exponent Elkies28.K28Q050.datum170.exponent
    Elkies28.K28Q050.datum168.root Elkies28.K28Q050.datum169.root Elkies28.K28Q050.datum170.root
    37585 37586 37587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum168 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum168 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum168 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum169 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum169 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum169 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum170 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum170 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum170 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139917) =
      [(37585, 2), (37586, 2), (37587, 2)])

/-- Fully split scalar CSR row 139918, above 449663. -/
theorem row_139918 : ordinaryPi (FullData.A.row (139918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449663) := ⟨Elkies28.K28Q050.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139918 : Fin 149155) 449663
    Elkies28.K28Q050.datum174.translatedRoot Elkies28.K28Q050.datum175.translatedRoot Elkies28.K28Q050.datum176.translatedRoot
    Elkies28.K28Q050.datum174.exponent Elkies28.K28Q050.datum175.exponent Elkies28.K28Q050.datum176.exponent
    Elkies28.K28Q050.datum174.root Elkies28.K28Q050.datum175.root Elkies28.K28Q050.datum176.root
    37591 37592 37593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum174 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum174 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum175 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum175 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum176 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum176 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139918) =
      [(37591, 2), (37592, 2), (37593, 2)])

/-- Fully split scalar CSR row 139919, above 449689. -/
theorem row_139919 : ordinaryPi (FullData.A.row (139919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449689) := ⟨Elkies28.K28Q050.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139919 : Fin 149155) 449689
    Elkies28.K28Q050.datum179.translatedRoot Elkies28.K28Q050.datum180.translatedRoot Elkies28.K28Q050.datum181.translatedRoot
    Elkies28.K28Q050.datum179.exponent Elkies28.K28Q050.datum180.exponent Elkies28.K28Q050.datum181.exponent
    Elkies28.K28Q050.datum179.root Elkies28.K28Q050.datum180.root Elkies28.K28Q050.datum181.root
    37596 37597 37598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum179 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum179 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum180 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum180 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum181 ∈ Elkies28.K28C187.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum181 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139919) =
      [(37596, 2), (37597, 2), (37598, 2)])

/-- Fully split scalar CSR row 139920, above 449759. -/
theorem row_139920 : ordinaryPi (FullData.A.row (139920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449759) := ⟨Elkies28.K28Q050.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139920 : Fin 149155) 449759
    Elkies28.K28Q050.datum184.translatedRoot Elkies28.K28Q050.datum185.translatedRoot Elkies28.K28Q050.datum186.translatedRoot
    Elkies28.K28Q050.datum184.exponent Elkies28.K28Q050.datum185.exponent Elkies28.K28Q050.datum186.exponent
    Elkies28.K28Q050.datum184.root Elkies28.K28Q050.datum185.root Elkies28.K28Q050.datum186.root
    37601 37602 37603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum184 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum184 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum184 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum185 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum185 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum185 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum186 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum186 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum186 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139920) =
      [(37601, 2), (37602, 2), (37603, 2)])

/-- Fully split scalar CSR row 139921, above 449773. -/
theorem row_139921 : ordinaryPi (FullData.A.row (139921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449773) := ⟨Elkies28.K28Q050.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139921 : Fin 149155) 449773
    Elkies28.K28Q050.datum188.translatedRoot Elkies28.K28Q050.datum189.translatedRoot Elkies28.K28Q050.datum190.translatedRoot
    Elkies28.K28Q050.datum188.exponent Elkies28.K28Q050.datum189.exponent Elkies28.K28Q050.datum190.exponent
    Elkies28.K28Q050.datum188.root Elkies28.K28Q050.datum189.root Elkies28.K28Q050.datum190.root
    37605 37606 37607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum188 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum188 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum188 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum189 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum189 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum190 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum190 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139921) =
      [(37605, 2), (37606, 2), (37607, 2)])

/-- Fully split scalar CSR row 139922, above 449921. -/
theorem row_139922 : ordinaryPi (FullData.A.row (139922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449921) := ⟨Elkies28.K28Q050.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139922 : Fin 149155) 449921
    Elkies28.K28Q050.datum195.translatedRoot Elkies28.K28Q050.datum196.translatedRoot Elkies28.K28Q050.datum197.translatedRoot
    Elkies28.K28Q050.datum195.exponent Elkies28.K28Q050.datum196.exponent Elkies28.K28Q050.datum197.exponent
    Elkies28.K28Q050.datum195.root Elkies28.K28Q050.datum196.root Elkies28.K28Q050.datum197.root
    37612 37613 37614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum195 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum195 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum196 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum196 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum196 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum197 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum197 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139922) =
      [(37612, 2), (37613, 2), (37614, 2)])

/-- Fully split scalar CSR row 139923, above 449959. -/
theorem row_139923 : ordinaryPi (FullData.A.row (139923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 449959) := ⟨Elkies28.K28Q050.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139923 : Fin 149155) 449959
    Elkies28.K28Q050.datum200.translatedRoot Elkies28.K28Q050.datum201.translatedRoot Elkies28.K28Q050.datum202.translatedRoot
    Elkies28.K28Q050.datum200.exponent Elkies28.K28Q050.datum201.exponent Elkies28.K28Q050.datum202.exponent
    Elkies28.K28Q050.datum200.root Elkies28.K28Q050.datum201.root Elkies28.K28Q050.datum202.root
    37617 37618 37619
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum200 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum200 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum201 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum201 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum202 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum202 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37619, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139923) =
      [(37617, 2), (37618, 2), (37619, 2)])

/-- Fully split scalar CSR row 139924, above 450137. -/
theorem row_139924 : ordinaryPi (FullData.A.row (139924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450137) := ⟨Elkies28.K28Q050.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139924 : Fin 149155) 450137
    Elkies28.K28Q050.datum212.translatedRoot Elkies28.K28Q050.datum213.translatedRoot Elkies28.K28Q050.datum214.translatedRoot
    Elkies28.K28Q050.datum212.exponent Elkies28.K28Q050.datum213.exponent Elkies28.K28Q050.datum214.exponent
    Elkies28.K28Q050.datum212.root Elkies28.K28Q050.datum213.root Elkies28.K28Q050.datum214.root
    37629 37630 37631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum212 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum212 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum213 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum213 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum214 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum214 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139924) =
      [(37629, 2), (37630, 2), (37631, 2)])

/-- Fully split scalar CSR row 139925, above 450161. -/
theorem row_139925 : ordinaryPi (FullData.A.row (139925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450161) := ⟨Elkies28.K28Q050.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139925 : Fin 149155) 450161
    Elkies28.K28Q050.datum215.translatedRoot Elkies28.K28Q050.datum216.translatedRoot Elkies28.K28Q050.datum217.translatedRoot
    Elkies28.K28Q050.datum215.exponent Elkies28.K28Q050.datum216.exponent Elkies28.K28Q050.datum217.exponent
    Elkies28.K28Q050.datum215.root Elkies28.K28Q050.datum216.root Elkies28.K28Q050.datum217.root
    37632 37633 37634
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum215 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum215 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum216 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum216 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum217 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum217 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37634, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139925) =
      [(37632, 2), (37633, 2), (37634, 2)])

/-- Fully split scalar CSR row 139926, above 450169. -/
theorem row_139926 : ordinaryPi (FullData.A.row (139926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450169) := ⟨Elkies28.K28Q050.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139926 : Fin 149155) 450169
    Elkies28.K28Q050.datum218.translatedRoot Elkies28.K28Q050.datum219.translatedRoot Elkies28.K28Q050.datum220.translatedRoot
    Elkies28.K28Q050.datum218.exponent Elkies28.K28Q050.datum219.exponent Elkies28.K28Q050.datum220.exponent
    Elkies28.K28Q050.datum218.root Elkies28.K28Q050.datum219.root Elkies28.K28Q050.datum220.root
    37635 37636 37637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum218 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum218 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum219 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum219 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum220 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum220 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139926) =
      [(37635, 2), (37636, 2), (37637, 2)])

/-- Fully split scalar CSR row 139927, above 450193. -/
theorem row_139927 : ordinaryPi (FullData.A.row (139927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450193) := ⟨Elkies28.K28Q050.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139927 : Fin 149155) 450193
    Elkies28.K28Q050.datum221.translatedRoot Elkies28.K28Q050.datum222.translatedRoot Elkies28.K28Q050.datum223.translatedRoot
    Elkies28.K28Q050.datum221.exponent Elkies28.K28Q050.datum222.exponent Elkies28.K28Q050.datum223.exponent
    Elkies28.K28Q050.datum221.root Elkies28.K28Q050.datum222.root Elkies28.K28Q050.datum223.root
    37638 37639 37640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum221 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum221 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum222 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum222 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum223 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum223 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139927) =
      [(37638, 2), (37639, 2), (37640, 2)])

/-- Fully split scalar CSR row 139928, above 450209. -/
theorem row_139928 : ordinaryPi (FullData.A.row (139928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450209) := ⟨Elkies28.K28Q050.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139928 : Fin 149155) 450209
    Elkies28.K28Q050.datum224.translatedRoot Elkies28.K28Q050.datum225.translatedRoot Elkies28.K28Q050.datum226.translatedRoot
    Elkies28.K28Q050.datum224.exponent Elkies28.K28Q050.datum225.exponent Elkies28.K28Q050.datum226.exponent
    Elkies28.K28Q050.datum224.root Elkies28.K28Q050.datum225.root Elkies28.K28Q050.datum226.root
    37641 37642 37643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum224 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum224 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum225 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum225 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum226 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum226 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139928) =
      [(37641, 2), (37642, 2), (37643, 2)])

/-- Fully split scalar CSR row 139929, above 450311. -/
theorem row_139929 : ordinaryPi (FullData.A.row (139929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450311) := ⟨Elkies28.K28Q050.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139929 : Fin 149155) 450311
    Elkies28.K28Q050.datum231.translatedRoot Elkies28.K28Q050.datum232.translatedRoot Elkies28.K28Q050.datum233.translatedRoot
    Elkies28.K28Q050.datum231.exponent Elkies28.K28Q050.datum232.exponent Elkies28.K28Q050.datum233.exponent
    Elkies28.K28Q050.datum231.root Elkies28.K28Q050.datum232.root Elkies28.K28Q050.datum233.root
    37648 37649 37650
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum231 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum231 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum231 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum232 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum232 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum233 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum233 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37650, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139929) =
      [(37648, 2), (37649, 2), (37650, 2)])

/-- Fully split scalar CSR row 139930, above 450413. -/
theorem row_139930 : ordinaryPi (FullData.A.row (139930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450413) := ⟨Elkies28.K28Q050.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139930 : Fin 149155) 450413
    Elkies28.K28Q050.datum241.translatedRoot Elkies28.K28Q050.datum242.translatedRoot Elkies28.K28Q050.datum243.translatedRoot
    Elkies28.K28Q050.datum241.exponent Elkies28.K28Q050.datum242.exponent Elkies28.K28Q050.datum243.exponent
    Elkies28.K28Q050.datum241.root Elkies28.K28Q050.datum242.root Elkies28.K28Q050.datum243.root
    37658 37659 37660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum241 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum241 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum241 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum242 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum242 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum243 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum243 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139930) =
      [(37658, 2), (37659, 2), (37660, 2)])

/-- Fully split scalar CSR row 139931, above 450431. -/
theorem row_139931 : ordinaryPi (FullData.A.row (139931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450431) := ⟨Elkies28.K28Q050.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139931 : Fin 149155) 450431
    Elkies28.K28Q050.datum245.translatedRoot Elkies28.K28Q050.datum246.translatedRoot Elkies28.K28Q050.datum247.translatedRoot
    Elkies28.K28Q050.datum245.exponent Elkies28.K28Q050.datum246.exponent Elkies28.K28Q050.datum247.exponent
    Elkies28.K28Q050.datum245.root Elkies28.K28Q050.datum246.root Elkies28.K28Q050.datum247.root
    37662 37663 37664
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum245 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum245 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum246 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum246 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum247 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum247 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum247 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37664, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139931) =
      [(37662, 2), (37663, 2), (37664, 2)])

/-- Fully split scalar CSR row 139932, above 450533. -/
theorem row_139932 : ordinaryPi (FullData.A.row (139932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450533) := ⟨Elkies28.K28Q050.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139932 : Fin 149155) 450533
    Elkies28.K28Q050.datum251.translatedRoot Elkies28.K28Q050.datum252.translatedRoot Elkies28.K28Q050.datum253.translatedRoot
    Elkies28.K28Q050.datum251.exponent Elkies28.K28Q050.datum252.exponent Elkies28.K28Q050.datum253.exponent
    Elkies28.K28Q050.datum251.root Elkies28.K28Q050.datum252.root Elkies28.K28Q050.datum253.root
    37668 37669 37670
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum251 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum251 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum252 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum252 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum253 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum253 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37670, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139932) =
      [(37668, 2), (37669, 2), (37670, 2)])

/-- Fully split scalar CSR row 139933, above 450563. -/
theorem row_139933 : ordinaryPi (FullData.A.row (139933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450563) := ⟨Elkies28.K28Q050.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139933 : Fin 149155) 450563
    Elkies28.K28Q050.datum254.translatedRoot Elkies28.K28Q050.datum255.translatedRoot Elkies28.K28Q050.datum256.translatedRoot
    Elkies28.K28Q050.datum254.exponent Elkies28.K28Q050.datum255.exponent Elkies28.K28Q050.datum256.exponent
    Elkies28.K28Q050.datum254.root Elkies28.K28Q050.datum255.root Elkies28.K28Q050.datum256.root
    37671 37672 37673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum254 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum254 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum255 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum255 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum256 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum256 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139933) =
      [(37671, 2), (37672, 2), (37673, 2)])

/-- Fully split scalar CSR row 139934, above 450581. -/
theorem row_139934 : ordinaryPi (FullData.A.row (139934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450581) := ⟨Elkies28.K28Q050.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139934 : Fin 149155) 450581
    Elkies28.K28Q050.datum257.translatedRoot Elkies28.K28Q050.datum258.translatedRoot Elkies28.K28Q050.datum259.translatedRoot
    Elkies28.K28Q050.datum257.exponent Elkies28.K28Q050.datum258.exponent Elkies28.K28Q050.datum259.exponent
    Elkies28.K28Q050.datum257.root Elkies28.K28Q050.datum258.root Elkies28.K28Q050.datum259.root
    37674 37675 37676
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum257 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum257 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum258 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum258 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum259 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum259 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37676, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139934) =
      [(37674, 2), (37675, 2), (37676, 2)])

/-- Fully split scalar CSR row 139935, above 450677. -/
theorem row_139935 : ordinaryPi (FullData.A.row (139935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450677) := ⟨Elkies28.K28Q050.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139935 : Fin 149155) 450677
    Elkies28.K28Q050.datum264.translatedRoot Elkies28.K28Q050.datum265.translatedRoot Elkies28.K28Q050.datum266.translatedRoot
    Elkies28.K28Q050.datum264.exponent Elkies28.K28Q050.datum265.exponent Elkies28.K28Q050.datum266.exponent
    Elkies28.K28Q050.datum264.root Elkies28.K28Q050.datum265.root Elkies28.K28Q050.datum266.root
    37681 37682 37683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum264 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum264 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum265 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum265 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum266 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum266 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139935) =
      [(37681, 2), (37682, 2), (37683, 2)])

/-- Fully split scalar CSR row 139936, above 450707. -/
theorem row_139936 : ordinaryPi (FullData.A.row (139936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450707) := ⟨Elkies28.K28Q050.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139936 : Fin 149155) 450707
    Elkies28.K28Q050.datum267.translatedRoot Elkies28.K28Q050.datum268.translatedRoot Elkies28.K28Q050.datum269.translatedRoot
    Elkies28.K28Q050.datum267.exponent Elkies28.K28Q050.datum268.exponent Elkies28.K28Q050.datum269.exponent
    Elkies28.K28Q050.datum267.root Elkies28.K28Q050.datum268.root Elkies28.K28Q050.datum269.root
    37684 37685 37686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum267 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum267 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum268 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum268 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum269 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum269 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139936) =
      [(37684, 2), (37685, 2), (37686, 2)])

/-- Fully split scalar CSR row 139937, above 450799. -/
theorem row_139937 : ordinaryPi (FullData.A.row (139937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450799) := ⟨Elkies28.K28Q050.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139937 : Fin 149155) 450799
    Elkies28.K28Q050.datum271.translatedRoot Elkies28.K28Q050.datum272.translatedRoot Elkies28.K28Q050.datum273.translatedRoot
    Elkies28.K28Q050.datum271.exponent Elkies28.K28Q050.datum272.exponent Elkies28.K28Q050.datum273.exponent
    Elkies28.K28Q050.datum271.root Elkies28.K28Q050.datum272.root Elkies28.K28Q050.datum273.root
    37688 37689 37690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum271 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum271 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum272 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum272 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum273 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum273 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139937) =
      [(37688, 2), (37689, 2), (37690, 2)])

/-- Fully split scalar CSR row 139938, above 450811. -/
theorem row_139938 : ordinaryPi (FullData.A.row (139938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450811) := ⟨Elkies28.K28Q050.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139938 : Fin 149155) 450811
    Elkies28.K28Q050.datum276.translatedRoot Elkies28.K28Q050.datum277.translatedRoot Elkies28.K28Q050.datum278.translatedRoot
    Elkies28.K28Q050.datum276.exponent Elkies28.K28Q050.datum277.exponent Elkies28.K28Q050.datum278.exponent
    Elkies28.K28Q050.datum276.root Elkies28.K28Q050.datum277.root Elkies28.K28Q050.datum278.root
    37693 37694 37695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum276 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum276 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum276 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum277 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum277 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum278 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum278 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139938) =
      [(37693, 2), (37694, 2), (37695, 2)])

/-- Fully split scalar CSR row 139939, above 450839. -/
theorem row_139939 : ordinaryPi (FullData.A.row (139939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450839) := ⟨Elkies28.K28Q050.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139939 : Fin 149155) 450839
    Elkies28.K28Q050.datum281.translatedRoot Elkies28.K28Q050.datum282.translatedRoot Elkies28.K28Q050.datum283.translatedRoot
    Elkies28.K28Q050.datum281.exponent Elkies28.K28Q050.datum282.exponent Elkies28.K28Q050.datum283.exponent
    Elkies28.K28Q050.datum281.root Elkies28.K28Q050.datum282.root Elkies28.K28Q050.datum283.root
    37698 37699 37700
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum281 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum281 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum282 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum282 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum283 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum283 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37700, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139939) =
      [(37698, 2), (37699, 2), (37700, 2)])

/-- Fully split scalar CSR row 139940, above 450949. -/
theorem row_139940 : ordinaryPi (FullData.A.row (139940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450949) := ⟨Elkies28.K28Q050.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139940 : Fin 149155) 450949
    Elkies28.K28Q050.datum291.translatedRoot Elkies28.K28Q050.datum292.translatedRoot Elkies28.K28Q050.datum293.translatedRoot
    Elkies28.K28Q050.datum291.exponent Elkies28.K28Q050.datum292.exponent Elkies28.K28Q050.datum293.exponent
    Elkies28.K28Q050.datum291.root Elkies28.K28Q050.datum292.root Elkies28.K28Q050.datum293.root
    37708 37709 37710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum291 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum291 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum292 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum292 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum293 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum293 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139940) =
      [(37708, 2), (37709, 2), (37710, 2)])

/-- Fully split scalar CSR row 139941, above 450971. -/
theorem row_139941 : ordinaryPi (FullData.A.row (139941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 450971) := ⟨Elkies28.K28Q050.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139941 : Fin 149155) 450971
    Elkies28.K28Q050.datum294.translatedRoot Elkies28.K28Q050.datum295.translatedRoot Elkies28.K28Q050.datum296.translatedRoot
    Elkies28.K28Q050.datum294.exponent Elkies28.K28Q050.datum295.exponent Elkies28.K28Q050.datum296.exponent
    Elkies28.K28Q050.datum294.root Elkies28.K28Q050.datum295.root Elkies28.K28Q050.datum296.root
    37711 37712 37713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum294 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum294 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum295 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum295 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum295 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum296 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum296 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum296 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139941) =
      [(37711, 2), (37712, 2), (37713, 2)])

/-- Fully split scalar CSR row 139942, above 451039. -/
theorem row_139942 : ordinaryPi (FullData.A.row (139942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451039) := ⟨Elkies28.K28Q050.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139942 : Fin 149155) 451039
    Elkies28.K28Q050.datum298.translatedRoot Elkies28.K28Q050.datum299.translatedRoot Elkies28.K28Q050.datum300.translatedRoot
    Elkies28.K28Q050.datum298.exponent Elkies28.K28Q050.datum299.exponent Elkies28.K28Q050.datum300.exponent
    Elkies28.K28Q050.datum298.root Elkies28.K28Q050.datum299.root Elkies28.K28Q050.datum300.root
    37715 37716 37717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum298 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum298 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum298 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum299 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum299 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum299 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum300 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum300 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum300 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139942) =
      [(37715, 2), (37716, 2), (37717, 2)])

/-- Fully split scalar CSR row 139943, above 451093. -/
theorem row_139943 : ordinaryPi (FullData.A.row (139943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451093) := ⟨Elkies28.K28Q050.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139943 : Fin 149155) 451093
    Elkies28.K28Q050.datum304.translatedRoot Elkies28.K28Q050.datum305.translatedRoot Elkies28.K28Q050.datum306.translatedRoot
    Elkies28.K28Q050.datum304.exponent Elkies28.K28Q050.datum305.exponent Elkies28.K28Q050.datum306.exponent
    Elkies28.K28Q050.datum304.root Elkies28.K28Q050.datum305.root Elkies28.K28Q050.datum306.root
    37721 37722 37723
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum304 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum304 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum305 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum305 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum306 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum306 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37723, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139943) =
      [(37721, 2), (37722, 2), (37723, 2)])

/-- Fully split scalar CSR row 139944, above 451097. -/
theorem row_139944 : ordinaryPi (FullData.A.row (139944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451097) := ⟨Elkies28.K28Q050.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139944 : Fin 149155) 451097
    Elkies28.K28Q050.datum307.translatedRoot Elkies28.K28Q050.datum308.translatedRoot Elkies28.K28Q050.datum309.translatedRoot
    Elkies28.K28Q050.datum307.exponent Elkies28.K28Q050.datum308.exponent Elkies28.K28Q050.datum309.exponent
    Elkies28.K28Q050.datum307.root Elkies28.K28Q050.datum308.root Elkies28.K28Q050.datum309.root
    37724 37725 37726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum307 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum307 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum307 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum308 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum308 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum309 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum309 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139944) =
      [(37724, 2), (37725, 2), (37726, 2)])

/-- Fully split scalar CSR row 139945, above 451177. -/
theorem row_139945 : ordinaryPi (FullData.A.row (139945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 451177) := ⟨Elkies28.K28Q050.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139945 : Fin 149155) 451177
    Elkies28.K28Q050.datum311.translatedRoot Elkies28.K28Q050.datum312.translatedRoot Elkies28.K28Q050.datum313.translatedRoot
    Elkies28.K28Q050.datum311.exponent Elkies28.K28Q050.datum312.exponent Elkies28.K28Q050.datum313.exponent
    Elkies28.K28Q050.datum311.root Elkies28.K28Q050.datum312.root Elkies28.K28Q050.datum313.root
    37728 37729 37730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum311 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum311 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum311 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum312 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum312 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum312 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum313 ∈ Elkies28.K28C188.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum313 ∈ Elkies28.K28T00N023.rawData := by
        rw [Elkies28.K28T00N023.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum313 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q050.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨37730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139945) =
      [(37728, 2), (37729, 2), (37730, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
