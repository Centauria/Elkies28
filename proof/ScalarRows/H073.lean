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
/-- Fully split scalar CSR row 140946, above 529649. -/
theorem row_140946 : ordinaryPi (FullData.A.row (140946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 529649) := ⟨Elkies28.K28Q065.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140946 : Fin 149155) 529649
    Elkies28.K28Q065.datum252.translatedRoot Elkies28.K28Q065.datum253.translatedRoot Elkies28.K28Q065.datum254.translatedRoot
    Elkies28.K28Q065.datum252.exponent Elkies28.K28Q065.datum253.exponent Elkies28.K28Q065.datum254.exponent
    Elkies28.K28Q065.datum252.root Elkies28.K28Q065.datum253.root Elkies28.K28Q065.datum254.root
    43669 43670 43671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum252 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum252 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum252 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum253 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum253 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum253 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum254 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum254 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140946) =
      [(43669, 2), (43670, 2), (43671, 2)])

/-- Fully split scalar CSR row 140947, above 529673. -/
theorem row_140947 : ordinaryPi (FullData.A.row (140947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 529673) := ⟨Elkies28.K28Q065.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140947 : Fin 149155) 529673
    Elkies28.K28Q065.datum256.translatedRoot Elkies28.K28Q065.datum257.translatedRoot Elkies28.K28Q065.datum258.translatedRoot
    Elkies28.K28Q065.datum256.exponent Elkies28.K28Q065.datum257.exponent Elkies28.K28Q065.datum258.exponent
    Elkies28.K28Q065.datum256.root Elkies28.K28Q065.datum257.root Elkies28.K28Q065.datum258.root
    43673 43674 43675
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum256 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum256 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum257 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum257 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum258 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum258 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43675, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140947) =
      [(43673, 2), (43674, 2), (43675, 2)])

/-- Fully split scalar CSR row 140948, above 529691. -/
theorem row_140948 : ordinaryPi (FullData.A.row (140948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 529691) := ⟨Elkies28.K28Q065.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140948 : Fin 149155) 529691
    Elkies28.K28Q065.datum261.translatedRoot Elkies28.K28Q065.datum262.translatedRoot Elkies28.K28Q065.datum263.translatedRoot
    Elkies28.K28Q065.datum261.exponent Elkies28.K28Q065.datum262.exponent Elkies28.K28Q065.datum263.exponent
    Elkies28.K28Q065.datum261.root Elkies28.K28Q065.datum262.root Elkies28.K28Q065.datum263.root
    43678 43679 43680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum261 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum261 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum261 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum262 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum262 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum262 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum263 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum263 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum263 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140948) =
      [(43678, 2), (43679, 2), (43680, 2)])

/-- Fully split scalar CSR row 140949, above 529961. -/
theorem row_140949 : ordinaryPi (FullData.A.row (140949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 529961) := ⟨Elkies28.K28Q065.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140949 : Fin 149155) 529961
    Elkies28.K28Q065.datum274.translatedRoot Elkies28.K28Q065.datum275.translatedRoot Elkies28.K28Q065.datum276.translatedRoot
    Elkies28.K28Q065.datum274.exponent Elkies28.K28Q065.datum275.exponent Elkies28.K28Q065.datum276.exponent
    Elkies28.K28Q065.datum274.root Elkies28.K28Q065.datum275.root Elkies28.K28Q065.datum276.root
    43691 43692 43693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum274 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum274 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum275 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum275 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum276 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum276 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140949) =
      [(43691, 2), (43692, 2), (43693, 2)])

/-- Fully split scalar CSR row 140950, above 530021. -/
theorem row_140950 : ordinaryPi (FullData.A.row (140950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530021) := ⟨Elkies28.K28Q065.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140950 : Fin 149155) 530021
    Elkies28.K28Q065.datum279.translatedRoot Elkies28.K28Q065.datum280.translatedRoot Elkies28.K28Q065.datum281.translatedRoot
    Elkies28.K28Q065.datum279.exponent Elkies28.K28Q065.datum280.exponent Elkies28.K28Q065.datum281.exponent
    Elkies28.K28Q065.datum279.root Elkies28.K28Q065.datum280.root Elkies28.K28Q065.datum281.root
    43696 43697 43698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum279 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum279 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum279 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum280 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum280 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum280 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum281 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum281 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum281 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140950) =
      [(43696, 2), (43697, 2), (43698, 2)])

/-- Fully split scalar CSR row 140951, above 530129. -/
theorem row_140951 : ordinaryPi (FullData.A.row (140951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530129) := ⟨Elkies28.K28Q065.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140951 : Fin 149155) 530129
    Elkies28.K28Q065.datum286.translatedRoot Elkies28.K28Q065.datum287.translatedRoot Elkies28.K28Q065.datum288.translatedRoot
    Elkies28.K28Q065.datum286.exponent Elkies28.K28Q065.datum287.exponent Elkies28.K28Q065.datum288.exponent
    Elkies28.K28Q065.datum286.root Elkies28.K28Q065.datum287.root Elkies28.K28Q065.datum288.root
    43703 43704 43705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum286 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum286 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum287 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum287 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum288 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum288 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140951) =
      [(43703, 2), (43704, 2), (43705, 2)])

/-- Fully split scalar CSR row 140952, above 530137. -/
theorem row_140952 : ordinaryPi (FullData.A.row (140952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530137) := ⟨Elkies28.K28Q065.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140952 : Fin 149155) 530137
    Elkies28.K28Q065.datum289.translatedRoot Elkies28.K28Q065.datum290.translatedRoot Elkies28.K28Q065.datum291.translatedRoot
    Elkies28.K28Q065.datum289.exponent Elkies28.K28Q065.datum290.exponent Elkies28.K28Q065.datum291.exponent
    Elkies28.K28Q065.datum289.root Elkies28.K28Q065.datum290.root Elkies28.K28Q065.datum291.root
    43706 43707 43708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum289 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum289 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum289 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum290 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum290 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum290 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum291 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum291 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140952) =
      [(43706, 2), (43707, 2), (43708, 2)])

/-- Fully split scalar CSR row 140953, above 530143. -/
theorem row_140953 : ordinaryPi (FullData.A.row (140953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530143) := ⟨Elkies28.K28Q065.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140953 : Fin 149155) 530143
    Elkies28.K28Q065.datum292.translatedRoot Elkies28.K28Q065.datum293.translatedRoot Elkies28.K28Q065.datum294.translatedRoot
    Elkies28.K28Q065.datum292.exponent Elkies28.K28Q065.datum293.exponent Elkies28.K28Q065.datum294.exponent
    Elkies28.K28Q065.datum292.root Elkies28.K28Q065.datum293.root Elkies28.K28Q065.datum294.root
    43709 43710 43711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum292 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum292 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum293 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum293 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum294 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum294 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum294 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140953) =
      [(43709, 2), (43710, 2), (43711, 2)])

/-- Fully split scalar CSR row 140954, above 530261. -/
theorem row_140954 : ordinaryPi (FullData.A.row (140954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530261) := ⟨Elkies28.K28Q065.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140954 : Fin 149155) 530261
    Elkies28.K28Q065.datum299.translatedRoot Elkies28.K28Q065.datum300.translatedRoot Elkies28.K28Q065.datum301.translatedRoot
    Elkies28.K28Q065.datum299.exponent Elkies28.K28Q065.datum300.exponent Elkies28.K28Q065.datum301.exponent
    Elkies28.K28Q065.datum299.root Elkies28.K28Q065.datum300.root Elkies28.K28Q065.datum301.root
    43716 43717 43718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum299 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum299 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum300 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum300 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum300 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum301 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum301 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum301 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140954) =
      [(43716, 2), (43717, 2), (43718, 2)])

/-- Fully split scalar CSR row 140955, above 530303. -/
theorem row_140955 : ordinaryPi (FullData.A.row (140955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530303) := ⟨Elkies28.K28Q065.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140955 : Fin 149155) 530303
    Elkies28.K28Q065.datum304.translatedRoot Elkies28.K28Q065.datum305.translatedRoot Elkies28.K28Q065.datum306.translatedRoot
    Elkies28.K28Q065.datum304.exponent Elkies28.K28Q065.datum305.exponent Elkies28.K28Q065.datum306.exponent
    Elkies28.K28Q065.datum304.root Elkies28.K28Q065.datum305.root Elkies28.K28Q065.datum306.root
    43721 43722 43723
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum304 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum304 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum305 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum305 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum306 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum306 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43723, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140955) =
      [(43721, 2), (43722, 2), (43723, 2)])

/-- Fully split scalar CSR row 140956, above 530353. -/
theorem row_140956 : ordinaryPi (FullData.A.row (140956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530353) := ⟨Elkies28.K28Q065.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140956 : Fin 149155) 530353
    Elkies28.K28Q065.datum309.translatedRoot Elkies28.K28Q065.datum310.translatedRoot Elkies28.K28Q065.datum311.translatedRoot
    Elkies28.K28Q065.datum309.exponent Elkies28.K28Q065.datum310.exponent Elkies28.K28Q065.datum311.exponent
    Elkies28.K28Q065.datum309.root Elkies28.K28Q065.datum310.root Elkies28.K28Q065.datum311.root
    43726 43727 43728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum309 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum309 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum310 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum310 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum310 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum311 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum311 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140956) =
      [(43726, 2), (43727, 2), (43728, 2)])

/-- Fully split scalar CSR row 140957, above 530507. -/
theorem row_140957 : ordinaryPi (FullData.A.row (140957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530507) := ⟨Elkies28.K28Q065.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140957 : Fin 149155) 530507
    Elkies28.K28Q065.datum317.translatedRoot Elkies28.K28Q065.datum318.translatedRoot Elkies28.K28Q065.datum319.translatedRoot
    Elkies28.K28Q065.datum317.exponent Elkies28.K28Q065.datum318.exponent Elkies28.K28Q065.datum319.exponent
    Elkies28.K28Q065.datum317.root Elkies28.K28Q065.datum318.root Elkies28.K28Q065.datum319.root
    43734 43735 43736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum317 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum317 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum318 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum318 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum319 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum319 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140957) =
      [(43734, 2), (43735, 2), (43736, 2)])

/-- Fully split scalar CSR row 140958, above 530539. -/
theorem row_140958 : ordinaryPi (FullData.A.row (140958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530539) := ⟨Elkies28.K28Q065.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140958 : Fin 149155) 530539
    Elkies28.K28Q065.datum323.translatedRoot Elkies28.K28Q065.datum324.translatedRoot Elkies28.K28Q065.datum325.translatedRoot
    Elkies28.K28Q065.datum323.exponent Elkies28.K28Q065.datum324.exponent Elkies28.K28Q065.datum325.exponent
    Elkies28.K28Q065.datum323.root Elkies28.K28Q065.datum324.root Elkies28.K28Q065.datum325.root
    43740 43741 43742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum323 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum323 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum323 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum324 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum324 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum324 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum325 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum325 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum325 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140958) =
      [(43740, 2), (43741, 2), (43742, 2)])

/-- Fully split scalar CSR row 140959, above 530609. -/
theorem row_140959 : ordinaryPi (FullData.A.row (140959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530609) := ⟨Elkies28.K28Q065.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140959 : Fin 149155) 530609
    Elkies28.K28Q065.datum330.translatedRoot Elkies28.K28Q065.datum331.translatedRoot Elkies28.K28Q065.datum332.translatedRoot
    Elkies28.K28Q065.datum330.exponent Elkies28.K28Q065.datum331.exponent Elkies28.K28Q065.datum332.exponent
    Elkies28.K28Q065.datum330.root Elkies28.K28Q065.datum331.root Elkies28.K28Q065.datum332.root
    43747 43748 43749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum330 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum330 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum331 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum331 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum332 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum332 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140959) =
      [(43747, 2), (43748, 2), (43749, 2)])

/-- Fully split scalar CSR row 140960, above 530693. -/
theorem row_140960 : ordinaryPi (FullData.A.row (140960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530693) := ⟨Elkies28.K28Q065.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140960 : Fin 149155) 530693
    Elkies28.K28Q065.datum336.translatedRoot Elkies28.K28Q065.datum337.translatedRoot Elkies28.K28Q065.datum338.translatedRoot
    Elkies28.K28Q065.datum336.exponent Elkies28.K28Q065.datum337.exponent Elkies28.K28Q065.datum338.exponent
    Elkies28.K28Q065.datum336.root Elkies28.K28Q065.datum337.root Elkies28.K28Q065.datum338.root
    43753 43754 43755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum336 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum336 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum336 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum337 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum337 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum337 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum338 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum338 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum338 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140960) =
      [(43753, 2), (43754, 2), (43755, 2)])

/-- Fully split scalar CSR row 140961, above 530701. -/
theorem row_140961 : ordinaryPi (FullData.A.row (140961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530701) := ⟨Elkies28.K28Q065.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140961 : Fin 149155) 530701
    Elkies28.K28Q065.datum339.translatedRoot Elkies28.K28Q065.datum340.translatedRoot Elkies28.K28Q065.datum341.translatedRoot
    Elkies28.K28Q065.datum339.exponent Elkies28.K28Q065.datum340.exponent Elkies28.K28Q065.datum341.exponent
    Elkies28.K28Q065.datum339.root Elkies28.K28Q065.datum340.root Elkies28.K28Q065.datum341.root
    43756 43757 43758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum339 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum339 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum339 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum340 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum340 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum341 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum341 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140961) =
      [(43756, 2), (43757, 2), (43758, 2)])

/-- Fully split scalar CSR row 140962, above 530741. -/
theorem row_140962 : ordinaryPi (FullData.A.row (140962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530741) := ⟨Elkies28.K28Q065.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140962 : Fin 149155) 530741
    Elkies28.K28Q065.datum343.translatedRoot Elkies28.K28Q065.datum344.translatedRoot Elkies28.K28Q065.datum345.translatedRoot
    Elkies28.K28Q065.datum343.exponent Elkies28.K28Q065.datum344.exponent Elkies28.K28Q065.datum345.exponent
    Elkies28.K28Q065.datum343.root Elkies28.K28Q065.datum344.root Elkies28.K28Q065.datum345.root
    43760 43761 43762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum343 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum343 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum343 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum344 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum344 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum344 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum345 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum345 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140962) =
      [(43760, 2), (43761, 2), (43762, 2)])

/-- Fully split scalar CSR row 140963, above 530861. -/
theorem row_140963 : ordinaryPi (FullData.A.row (140963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530861) := ⟨Elkies28.K28Q065.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140963 : Fin 149155) 530861
    Elkies28.K28Q065.datum352.translatedRoot Elkies28.K28Q065.datum353.translatedRoot Elkies28.K28Q065.datum354.translatedRoot
    Elkies28.K28Q065.datum352.exponent Elkies28.K28Q065.datum353.exponent Elkies28.K28Q065.datum354.exponent
    Elkies28.K28Q065.datum352.root Elkies28.K28Q065.datum353.root Elkies28.K28Q065.datum354.root
    43769 43770 43771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum352 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum352 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum352 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum353 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum353 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum354 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum354 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140963) =
      [(43769, 2), (43770, 2), (43771, 2)])

/-- Fully split scalar CSR row 140964, above 530911. -/
theorem row_140964 : ordinaryPi (FullData.A.row (140964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 530911) := ⟨Elkies28.K28Q065.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140964 : Fin 149155) 530911
    Elkies28.K28Q065.datum355.translatedRoot Elkies28.K28Q065.datum356.translatedRoot Elkies28.K28Q065.datum357.translatedRoot
    Elkies28.K28Q065.datum355.exponent Elkies28.K28Q065.datum356.exponent Elkies28.K28Q065.datum357.exponent
    Elkies28.K28Q065.datum355.root Elkies28.K28Q065.datum356.root Elkies28.K28Q065.datum357.root
    43772 43773 43774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum355 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum355 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum355 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum356 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum356 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum356 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum357 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum357 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum357 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140964) =
      [(43772, 2), (43773, 2), (43774, 2)])

/-- Fully split scalar CSR row 140965, above 531121. -/
theorem row_140965 : ordinaryPi (FullData.A.row (140965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 531121) := ⟨Elkies28.K28Q065.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140965 : Fin 149155) 531121
    Elkies28.K28Q065.datum363.translatedRoot Elkies28.K28Q065.datum364.translatedRoot Elkies28.K28Q065.datum365.translatedRoot
    Elkies28.K28Q065.datum363.exponent Elkies28.K28Q065.datum364.exponent Elkies28.K28Q065.datum365.exponent
    Elkies28.K28Q065.datum363.root Elkies28.K28Q065.datum364.root Elkies28.K28Q065.datum365.root
    43780 43781 43782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum363 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum363 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum364 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum364 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum365 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum365 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140965) =
      [(43780, 2), (43781, 2), (43782, 2)])

/-- Fully split scalar CSR row 140966, above 531163. -/
theorem row_140966 : ordinaryPi (FullData.A.row (140966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 531163) := ⟨Elkies28.K28Q065.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140966 : Fin 149155) 531163
    Elkies28.K28Q065.datum368.translatedRoot Elkies28.K28Q065.datum369.translatedRoot Elkies28.K28Q065.datum370.translatedRoot
    Elkies28.K28Q065.datum368.exponent Elkies28.K28Q065.datum369.exponent Elkies28.K28Q065.datum370.exponent
    Elkies28.K28Q065.datum368.root Elkies28.K28Q065.datum369.root Elkies28.K28Q065.datum370.root
    43785 43786 43787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum368 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum368 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum369 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum369 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum370 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum370 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140966) =
      [(43785, 2), (43786, 2), (43787, 2)])

/-- Fully split scalar CSR row 140967, above 531169. -/
theorem row_140967 : ordinaryPi (FullData.A.row (140967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 531169) := ⟨Elkies28.K28Q065.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140967 : Fin 149155) 531169
    Elkies28.K28Q065.datum371.translatedRoot Elkies28.K28Q065.datum372.translatedRoot Elkies28.K28Q065.datum373.translatedRoot
    Elkies28.K28Q065.datum371.exponent Elkies28.K28Q065.datum372.exponent Elkies28.K28Q065.datum373.exponent
    Elkies28.K28Q065.datum371.root Elkies28.K28Q065.datum372.root Elkies28.K28Q065.datum373.root
    43788 43789 43790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum371 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum371 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum371 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum372 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum372 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum372 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum373 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum373 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum373 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140967) =
      [(43788, 2), (43789, 2), (43790, 2)])

/-- Fully split scalar CSR row 140968, above 531173. -/
theorem row_140968 : ordinaryPi (FullData.A.row (140968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 531173) := ⟨Elkies28.K28Q065.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140968 : Fin 149155) 531173
    Elkies28.K28Q065.datum374.translatedRoot Elkies28.K28Q065.datum375.translatedRoot Elkies28.K28Q065.datum376.translatedRoot
    Elkies28.K28Q065.datum374.exponent Elkies28.K28Q065.datum375.exponent Elkies28.K28Q065.datum376.exponent
    Elkies28.K28Q065.datum374.root Elkies28.K28Q065.datum375.root Elkies28.K28Q065.datum376.root
    43791 43792 43793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum374 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum374 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum374 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum375 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum375 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum376 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum376 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum376 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140968) =
      [(43791, 2), (43792, 2), (43793, 2)])

/-- Fully split scalar CSR row 140969, above 531263. -/
theorem row_140969 : ordinaryPi (FullData.A.row (140969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 531263) := ⟨Elkies28.K28Q065.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140969 : Fin 149155) 531263
    Elkies28.K28Q065.datum382.translatedRoot Elkies28.K28Q065.datum383.translatedRoot Elkies28.K28Q065.datum384.translatedRoot
    Elkies28.K28Q065.datum382.exponent Elkies28.K28Q065.datum383.exponent Elkies28.K28Q065.datum384.exponent
    Elkies28.K28Q065.datum382.root Elkies28.K28Q065.datum383.root Elkies28.K28Q065.datum384.root
    43799 43800 43801
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum382 ∈ Elkies28.K28C218.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum382 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum382 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum383 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum383 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum383 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum384 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum384 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43801, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140969) =
      [(43799, 2), (43800, 2), (43801, 2)])

/-- Fully split scalar CSR row 140970, above 531331. -/
theorem row_140970 : ordinaryPi (FullData.A.row (140970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 531331) := ⟨Elkies28.K28Q065.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140970 : Fin 149155) 531331
    Elkies28.K28Q065.datum388.translatedRoot Elkies28.K28Q065.datum389.translatedRoot Elkies28.K28Q065.datum390.translatedRoot
    Elkies28.K28Q065.datum388.exponent Elkies28.K28Q065.datum389.exponent Elkies28.K28Q065.datum390.exponent
    Elkies28.K28Q065.datum388.root Elkies28.K28Q065.datum389.root Elkies28.K28Q065.datum390.root
    43805 43806 43807
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum388 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum388 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum388 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum389 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum389 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum389 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum390 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum390 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43807, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140970) =
      [(43805, 2), (43806, 2), (43807, 2)])

/-- Fully split scalar CSR row 140971, above 531337. -/
theorem row_140971 : ordinaryPi (FullData.A.row (140971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 531337) := ⟨Elkies28.K28Q065.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140971 : Fin 149155) 531337
    Elkies28.K28Q065.datum391.translatedRoot Elkies28.K28Q065.datum392.translatedRoot Elkies28.K28Q065.datum393.translatedRoot
    Elkies28.K28Q065.datum391.exponent Elkies28.K28Q065.datum392.exponent Elkies28.K28Q065.datum393.exponent
    Elkies28.K28Q065.datum391.root Elkies28.K28Q065.datum392.root Elkies28.K28Q065.datum393.root
    43808 43809 43810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum391 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum391 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum392 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum392 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum392 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum393 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum393 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum393 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140971) =
      [(43808, 2), (43809, 2), (43810, 2)])

/-- Fully split scalar CSR row 140972, above 531551. -/
theorem row_140972 : ordinaryPi (FullData.A.row (140972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 531551) := ⟨Elkies28.K28Q066.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140972 : Fin 149155) 531551
    Elkies28.K28Q066.datum001.translatedRoot Elkies28.K28Q066.datum002.translatedRoot Elkies28.K28Q066.datum003.translatedRoot
    Elkies28.K28Q066.datum001.exponent Elkies28.K28Q066.datum002.exponent Elkies28.K28Q066.datum003.exponent
    Elkies28.K28Q066.datum001.root Elkies28.K28Q066.datum002.root Elkies28.K28Q066.datum003.root
    43818 43819 43820
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum001 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum001 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum001 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum002 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum002 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum002 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum003 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum003 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum003 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43820, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140972) =
      [(43818, 2), (43819, 2), (43820, 2)])

/-- Fully split scalar CSR row 140973, above 531613. -/
theorem row_140973 : ordinaryPi (FullData.A.row (140973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 531613) := ⟨Elkies28.K28Q066.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140973 : Fin 149155) 531613
    Elkies28.K28Q066.datum006.translatedRoot Elkies28.K28Q066.datum007.translatedRoot Elkies28.K28Q066.datum008.translatedRoot
    Elkies28.K28Q066.datum006.exponent Elkies28.K28Q066.datum007.exponent Elkies28.K28Q066.datum008.exponent
    Elkies28.K28Q066.datum006.root Elkies28.K28Q066.datum007.root Elkies28.K28Q066.datum008.root
    43823 43824 43825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum006 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum006 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum006 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum007 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum007 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum007 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum008 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum008 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum008 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140973) =
      [(43823, 2), (43824, 2), (43825, 2)])

/-- Fully split scalar CSR row 140974, above 531673. -/
theorem row_140974 : ordinaryPi (FullData.A.row (140974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 531673) := ⟨Elkies28.K28Q066.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140974 : Fin 149155) 531673
    Elkies28.K28Q066.datum011.translatedRoot Elkies28.K28Q066.datum012.translatedRoot Elkies28.K28Q066.datum013.translatedRoot
    Elkies28.K28Q066.datum011.exponent Elkies28.K28Q066.datum012.exponent Elkies28.K28Q066.datum013.exponent
    Elkies28.K28Q066.datum011.root Elkies28.K28Q066.datum012.root Elkies28.K28Q066.datum013.root
    43828 43829 43830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum011 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum011 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum011 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum012 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum012 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum012 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum013 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum013 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum013 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140974) =
      [(43828, 2), (43829, 2), (43830, 2)])

/-- Fully split scalar CSR row 140975, above 531689. -/
theorem row_140975 : ordinaryPi (FullData.A.row (140975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 531689) := ⟨Elkies28.K28Q066.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140975 : Fin 149155) 531689
    Elkies28.K28Q066.datum014.translatedRoot Elkies28.K28Q066.datum015.translatedRoot Elkies28.K28Q066.datum016.translatedRoot
    Elkies28.K28Q066.datum014.exponent Elkies28.K28Q066.datum015.exponent Elkies28.K28Q066.datum016.exponent
    Elkies28.K28Q066.datum014.root Elkies28.K28Q066.datum015.root Elkies28.K28Q066.datum016.root
    43831 43832 43833
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum014 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum014 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum014 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum015 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum015 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum015 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum016 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum016 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum016 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43833, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140975) =
      [(43831, 2), (43832, 2), (43833, 2)])

/-- Fully split scalar CSR row 140976, above 531857. -/
theorem row_140976 : ordinaryPi (FullData.A.row (140976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 531857) := ⟨Elkies28.K28Q066.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140976 : Fin 149155) 531857
    Elkies28.K28Q066.datum021.translatedRoot Elkies28.K28Q066.datum022.translatedRoot Elkies28.K28Q066.datum023.translatedRoot
    Elkies28.K28Q066.datum021.exponent Elkies28.K28Q066.datum022.exponent Elkies28.K28Q066.datum023.exponent
    Elkies28.K28Q066.datum021.root Elkies28.K28Q066.datum022.root Elkies28.K28Q066.datum023.root
    43838 43839 43840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum021 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum021 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum021 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum022 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum022 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum022 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum023 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum023 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum023 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140976) =
      [(43838, 2), (43839, 2), (43840, 2)])

/-- Fully split scalar CSR row 140977, above 531863. -/
theorem row_140977 : ordinaryPi (FullData.A.row (140977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 531863) := ⟨Elkies28.K28Q066.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140977 : Fin 149155) 531863
    Elkies28.K28Q066.datum024.translatedRoot Elkies28.K28Q066.datum025.translatedRoot Elkies28.K28Q066.datum026.translatedRoot
    Elkies28.K28Q066.datum024.exponent Elkies28.K28Q066.datum025.exponent Elkies28.K28Q066.datum026.exponent
    Elkies28.K28Q066.datum024.root Elkies28.K28Q066.datum025.root Elkies28.K28Q066.datum026.root
    43841 43842 43843
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum024 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum024 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum024 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum025 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum025 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum025 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum026 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum026 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum026 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43843, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140977) =
      [(43841, 2), (43842, 2), (43843, 2)])

/-- Fully split scalar CSR row 140978, above 532033. -/
theorem row_140978 : ordinaryPi (FullData.A.row (140978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532033) := ⟨Elkies28.K28Q066.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140978 : Fin 149155) 532033
    Elkies28.K28Q066.datum037.translatedRoot Elkies28.K28Q066.datum038.translatedRoot Elkies28.K28Q066.datum039.translatedRoot
    Elkies28.K28Q066.datum037.exponent Elkies28.K28Q066.datum038.exponent Elkies28.K28Q066.datum039.exponent
    Elkies28.K28Q066.datum037.root Elkies28.K28Q066.datum038.root Elkies28.K28Q066.datum039.root
    43854 43855 43856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum037 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum037 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum037 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum038 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum038 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum038 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum039 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum039 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum039 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140978) =
      [(43854, 2), (43855, 2), (43856, 2)])

/-- Fully split scalar CSR row 140979, above 532061. -/
theorem row_140979 : ordinaryPi (FullData.A.row (140979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532061) := ⟨Elkies28.K28Q066.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140979 : Fin 149155) 532061
    Elkies28.K28Q066.datum040.translatedRoot Elkies28.K28Q066.datum041.translatedRoot Elkies28.K28Q066.datum042.translatedRoot
    Elkies28.K28Q066.datum040.exponent Elkies28.K28Q066.datum041.exponent Elkies28.K28Q066.datum042.exponent
    Elkies28.K28Q066.datum040.root Elkies28.K28Q066.datum041.root Elkies28.K28Q066.datum042.root
    43857 43858 43859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum040 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum040 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum040 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum041 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum041 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum042 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum042 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140979) =
      [(43857, 2), (43858, 2), (43859, 2)])

/-- Fully split scalar CSR row 140980, above 532099. -/
theorem row_140980 : ordinaryPi (FullData.A.row (140980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532099) := ⟨Elkies28.K28Q066.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140980 : Fin 149155) 532099
    Elkies28.K28Q066.datum045.translatedRoot Elkies28.K28Q066.datum046.translatedRoot Elkies28.K28Q066.datum047.translatedRoot
    Elkies28.K28Q066.datum045.exponent Elkies28.K28Q066.datum046.exponent Elkies28.K28Q066.datum047.exponent
    Elkies28.K28Q066.datum045.root Elkies28.K28Q066.datum046.root Elkies28.K28Q066.datum047.root
    43862 43863 43864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum045 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum045 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum045 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum046 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum046 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum046 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum047 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum047 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140980) =
      [(43862, 2), (43863, 2), (43864, 2)])

/-- Fully split scalar CSR row 140981, above 532163. -/
theorem row_140981 : ordinaryPi (FullData.A.row (140981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532163) := ⟨Elkies28.K28Q066.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140981 : Fin 149155) 532163
    Elkies28.K28Q066.datum049.translatedRoot Elkies28.K28Q066.datum050.translatedRoot Elkies28.K28Q066.datum051.translatedRoot
    Elkies28.K28Q066.datum049.exponent Elkies28.K28Q066.datum050.exponent Elkies28.K28Q066.datum051.exponent
    Elkies28.K28Q066.datum049.root Elkies28.K28Q066.datum050.root Elkies28.K28Q066.datum051.root
    43866 43867 43868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum049 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum049 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum049 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum050 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum050 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum050 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum051 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum051 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum051 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140981) =
      [(43866, 2), (43867, 2), (43868, 2)])

/-- Fully split scalar CSR row 140982, above 532261. -/
theorem row_140982 : ordinaryPi (FullData.A.row (140982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532261) := ⟨Elkies28.K28Q066.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140982 : Fin 149155) 532261
    Elkies28.K28Q066.datum056.translatedRoot Elkies28.K28Q066.datum057.translatedRoot Elkies28.K28Q066.datum058.translatedRoot
    Elkies28.K28Q066.datum056.exponent Elkies28.K28Q066.datum057.exponent Elkies28.K28Q066.datum058.exponent
    Elkies28.K28Q066.datum056.root Elkies28.K28Q066.datum057.root Elkies28.K28Q066.datum058.root
    43873 43874 43875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum056 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum056 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum056 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum057 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum057 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum057 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum058 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum058 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140982) =
      [(43873, 2), (43874, 2), (43875, 2)])

/-- Fully split scalar CSR row 140983, above 532313. -/
theorem row_140983 : ordinaryPi (FullData.A.row (140983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532313) := ⟨Elkies28.K28Q066.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140983 : Fin 149155) 532313
    Elkies28.K28Q066.datum061.translatedRoot Elkies28.K28Q066.datum062.translatedRoot Elkies28.K28Q066.datum063.translatedRoot
    Elkies28.K28Q066.datum061.exponent Elkies28.K28Q066.datum062.exponent Elkies28.K28Q066.datum063.exponent
    Elkies28.K28Q066.datum061.root Elkies28.K28Q066.datum062.root Elkies28.K28Q066.datum063.root
    43878 43879 43880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum061 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum061 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum061 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum062 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum062 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum062 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum063 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum063 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum063 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140983) =
      [(43878, 2), (43879, 2), (43880, 2)])

/-- Fully split scalar CSR row 140984, above 532327. -/
theorem row_140984 : ordinaryPi (FullData.A.row (140984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532327) := ⟨Elkies28.K28Q066.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140984 : Fin 149155) 532327
    Elkies28.K28Q066.datum064.translatedRoot Elkies28.K28Q066.datum065.translatedRoot Elkies28.K28Q066.datum066.translatedRoot
    Elkies28.K28Q066.datum064.exponent Elkies28.K28Q066.datum065.exponent Elkies28.K28Q066.datum066.exponent
    Elkies28.K28Q066.datum064.root Elkies28.K28Q066.datum065.root Elkies28.K28Q066.datum066.root
    43881 43882 43883
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum064 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum064 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum064 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum065 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum065 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum065 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum066 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum066 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43883, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140984) =
      [(43881, 2), (43882, 2), (43883, 2)])

/-- Fully split scalar CSR row 140985, above 532331. -/
theorem row_140985 : ordinaryPi (FullData.A.row (140985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532331) := ⟨Elkies28.K28Q066.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140985 : Fin 149155) 532331
    Elkies28.K28Q066.datum067.translatedRoot Elkies28.K28Q066.datum068.translatedRoot Elkies28.K28Q066.datum069.translatedRoot
    Elkies28.K28Q066.datum067.exponent Elkies28.K28Q066.datum068.exponent Elkies28.K28Q066.datum069.exponent
    Elkies28.K28Q066.datum067.root Elkies28.K28Q066.datum068.root Elkies28.K28Q066.datum069.root
    43884 43885 43886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum067 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum067 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum068 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum068 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum069 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum069 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140985) =
      [(43884, 2), (43885, 2), (43886, 2)])

/-- Fully split scalar CSR row 140986, above 532531. -/
theorem row_140986 : ordinaryPi (FullData.A.row (140986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532531) := ⟨Elkies28.K28Q066.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140986 : Fin 149155) 532531
    Elkies28.K28Q066.datum079.translatedRoot Elkies28.K28Q066.datum080.translatedRoot Elkies28.K28Q066.datum081.translatedRoot
    Elkies28.K28Q066.datum079.exponent Elkies28.K28Q066.datum080.exponent Elkies28.K28Q066.datum081.exponent
    Elkies28.K28Q066.datum079.root Elkies28.K28Q066.datum080.root Elkies28.K28Q066.datum081.root
    43896 43897 43898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum079 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum079 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum079 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum080 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum080 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum080 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum081 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum081 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum081 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140986) =
      [(43896, 2), (43897, 2), (43898, 2)])

/-- Fully split scalar CSR row 140987, above 532633. -/
theorem row_140987 : ordinaryPi (FullData.A.row (140987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532633) := ⟨Elkies28.K28Q066.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140987 : Fin 149155) 532633
    Elkies28.K28Q066.datum085.translatedRoot Elkies28.K28Q066.datum086.translatedRoot Elkies28.K28Q066.datum087.translatedRoot
    Elkies28.K28Q066.datum085.exponent Elkies28.K28Q066.datum086.exponent Elkies28.K28Q066.datum087.exponent
    Elkies28.K28Q066.datum085.root Elkies28.K28Q066.datum086.root Elkies28.K28Q066.datum087.root
    43902 43903 43904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum085 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum085 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum086 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum086 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum086 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum087 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum087 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140987) =
      [(43902, 2), (43903, 2), (43904, 2)])

/-- Fully split scalar CSR row 140988, above 532757. -/
theorem row_140988 : ordinaryPi (FullData.A.row (140988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532757) := ⟨Elkies28.K28Q066.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140988 : Fin 149155) 532757
    Elkies28.K28Q066.datum095.translatedRoot Elkies28.K28Q066.datum096.translatedRoot Elkies28.K28Q066.datum097.translatedRoot
    Elkies28.K28Q066.datum095.exponent Elkies28.K28Q066.datum096.exponent Elkies28.K28Q066.datum097.exponent
    Elkies28.K28Q066.datum095.root Elkies28.K28Q066.datum096.root Elkies28.K28Q066.datum097.root
    43912 43913 43914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum095 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum095 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum095 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum096 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum096 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum096 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum097 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum097 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum097 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140988) =
      [(43912, 2), (43913, 2), (43914, 2)])

/-- Fully split scalar CSR row 140989, above 532783. -/
theorem row_140989 : ordinaryPi (FullData.A.row (140989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532783) := ⟨Elkies28.K28Q066.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140989 : Fin 149155) 532783
    Elkies28.K28Q066.datum099.translatedRoot Elkies28.K28Q066.datum100.translatedRoot Elkies28.K28Q066.datum101.translatedRoot
    Elkies28.K28Q066.datum099.exponent Elkies28.K28Q066.datum100.exponent Elkies28.K28Q066.datum101.exponent
    Elkies28.K28Q066.datum099.root Elkies28.K28Q066.datum100.root Elkies28.K28Q066.datum101.root
    43916 43917 43918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum099 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum099 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum100 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum100 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum101 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum101 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140989) =
      [(43916, 2), (43917, 2), (43918, 2)])

/-- Fully split scalar CSR row 140990, above 532867. -/
theorem row_140990 : ordinaryPi (FullData.A.row (140990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532867) := ⟨Elkies28.K28Q066.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140990 : Fin 149155) 532867
    Elkies28.K28Q066.datum107.translatedRoot Elkies28.K28Q066.datum108.translatedRoot Elkies28.K28Q066.datum109.translatedRoot
    Elkies28.K28Q066.datum107.exponent Elkies28.K28Q066.datum108.exponent Elkies28.K28Q066.datum109.exponent
    Elkies28.K28Q066.datum107.root Elkies28.K28Q066.datum108.root Elkies28.K28Q066.datum109.root
    43924 43925 43926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum107 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum107 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum108 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum108 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum109 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum109 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum109 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140990) =
      [(43924, 2), (43925, 2), (43926, 2)])

/-- Fully split scalar CSR row 140991, above 532981. -/
theorem row_140991 : ordinaryPi (FullData.A.row (140991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 532981) := ⟨Elkies28.K28Q066.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140991 : Fin 149155) 532981
    Elkies28.K28Q066.datum113.translatedRoot Elkies28.K28Q066.datum114.translatedRoot Elkies28.K28Q066.datum115.translatedRoot
    Elkies28.K28Q066.datum113.exponent Elkies28.K28Q066.datum114.exponent Elkies28.K28Q066.datum115.exponent
    Elkies28.K28Q066.datum113.root Elkies28.K28Q066.datum114.root Elkies28.K28Q066.datum115.root
    43930 43931 43932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum113 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum113 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum113 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum114 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum114 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum114 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum115 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum115 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum115 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140991) =
      [(43930, 2), (43931, 2), (43932, 2)])

/-- Fully split scalar CSR row 140992, above 533003. -/
theorem row_140992 : ordinaryPi (FullData.A.row (140992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533003) := ⟨Elkies28.K28Q066.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140992 : Fin 149155) 533003
    Elkies28.K28Q066.datum117.translatedRoot Elkies28.K28Q066.datum118.translatedRoot Elkies28.K28Q066.datum119.translatedRoot
    Elkies28.K28Q066.datum117.exponent Elkies28.K28Q066.datum118.exponent Elkies28.K28Q066.datum119.exponent
    Elkies28.K28Q066.datum117.root Elkies28.K28Q066.datum118.root Elkies28.K28Q066.datum119.root
    43934 43935 43936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum117 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum117 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum118 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum118 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum118 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum119 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum119 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum119 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140992) =
      [(43934, 2), (43935, 2), (43936, 2)])

/-- Fully split scalar CSR row 140993, above 533053. -/
theorem row_140993 : ordinaryPi (FullData.A.row (140993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533053) := ⟨Elkies28.K28Q066.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140993 : Fin 149155) 533053
    Elkies28.K28Q066.datum124.translatedRoot Elkies28.K28Q066.datum125.translatedRoot Elkies28.K28Q066.datum126.translatedRoot
    Elkies28.K28Q066.datum124.exponent Elkies28.K28Q066.datum125.exponent Elkies28.K28Q066.datum126.exponent
    Elkies28.K28Q066.datum124.root Elkies28.K28Q066.datum125.root Elkies28.K28Q066.datum126.root
    43941 43942 43943
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum124 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum124 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum124 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum125 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum125 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum125 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum126 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum126 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum126 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43943, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140993) =
      [(43941, 2), (43942, 2), (43943, 2)])

/-- Fully split scalar CSR row 140994, above 533063. -/
theorem row_140994 : ordinaryPi (FullData.A.row (140994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533063) := ⟨Elkies28.K28Q066.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140994 : Fin 149155) 533063
    Elkies28.K28Q066.datum127.translatedRoot Elkies28.K28Q066.datum128.translatedRoot Elkies28.K28Q066.datum129.translatedRoot
    Elkies28.K28Q066.datum127.exponent Elkies28.K28Q066.datum128.exponent Elkies28.K28Q066.datum129.exponent
    Elkies28.K28Q066.datum127.root Elkies28.K28Q066.datum128.root Elkies28.K28Q066.datum129.root
    43944 43945 43946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum127 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum127 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum127 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum128 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum128 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum129 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum129 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140994) =
      [(43944, 2), (43945, 2), (43946, 2)])

/-- Fully split scalar CSR row 140995, above 533077. -/
theorem row_140995 : ordinaryPi (FullData.A.row (140995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533077) := ⟨Elkies28.K28Q066.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140995 : Fin 149155) 533077
    Elkies28.K28Q066.datum130.translatedRoot Elkies28.K28Q066.datum131.translatedRoot Elkies28.K28Q066.datum132.translatedRoot
    Elkies28.K28Q066.datum130.exponent Elkies28.K28Q066.datum131.exponent Elkies28.K28Q066.datum132.exponent
    Elkies28.K28Q066.datum130.root Elkies28.K28Q066.datum131.root Elkies28.K28Q066.datum132.root
    43947 43948 43949
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum130 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum130 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum131 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum131 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum132 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum132 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43949, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140995) =
      [(43947, 2), (43948, 2), (43949, 2)])

/-- Fully split scalar CSR row 140996, above 533111. -/
theorem row_140996 : ordinaryPi (FullData.A.row (140996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533111) := ⟨Elkies28.K28Q066.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140996 : Fin 149155) 533111
    Elkies28.K28Q066.datum134.translatedRoot Elkies28.K28Q066.datum135.translatedRoot Elkies28.K28Q066.datum136.translatedRoot
    Elkies28.K28Q066.datum134.exponent Elkies28.K28Q066.datum135.exponent Elkies28.K28Q066.datum136.exponent
    Elkies28.K28Q066.datum134.root Elkies28.K28Q066.datum135.root Elkies28.K28Q066.datum136.root
    43951 43952 43953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum134 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum134 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum135 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum135 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum136 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum136 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum136 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140996) =
      [(43951, 2), (43952, 2), (43953, 2)])

/-- Fully split scalar CSR row 140997, above 533177. -/
theorem row_140997 : ordinaryPi (FullData.A.row (140997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533177) := ⟨Elkies28.K28Q066.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140997 : Fin 149155) 533177
    Elkies28.K28Q066.datum139.translatedRoot Elkies28.K28Q066.datum140.translatedRoot Elkies28.K28Q066.datum141.translatedRoot
    Elkies28.K28Q066.datum139.exponent Elkies28.K28Q066.datum140.exponent Elkies28.K28Q066.datum141.exponent
    Elkies28.K28Q066.datum139.root Elkies28.K28Q066.datum140.root Elkies28.K28Q066.datum141.root
    43956 43957 43958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum139 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum139 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum139 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum140 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum140 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum140 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum141 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum141 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum141 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140997) =
      [(43956, 2), (43957, 2), (43958, 2)])

/-- Fully split scalar CSR row 140998, above 533213. -/
theorem row_140998 : ordinaryPi (FullData.A.row (140998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533213) := ⟨Elkies28.K28Q066.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140998 : Fin 149155) 533213
    Elkies28.K28Q066.datum143.translatedRoot Elkies28.K28Q066.datum144.translatedRoot Elkies28.K28Q066.datum145.translatedRoot
    Elkies28.K28Q066.datum143.exponent Elkies28.K28Q066.datum144.exponent Elkies28.K28Q066.datum145.exponent
    Elkies28.K28Q066.datum143.root Elkies28.K28Q066.datum144.root Elkies28.K28Q066.datum145.root
    43960 43961 43962
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum143 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum143 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum143 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum144 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum144 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum144 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum145 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum145 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum145 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43962, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140998) =
      [(43960, 2), (43961, 2), (43962, 2)])

/-- Fully split scalar CSR row 140999, above 533227. -/
theorem row_140999 : ordinaryPi (FullData.A.row (140999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533227) := ⟨Elkies28.K28Q066.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140999 : Fin 149155) 533227
    Elkies28.K28Q066.datum146.translatedRoot Elkies28.K28Q066.datum147.translatedRoot Elkies28.K28Q066.datum148.translatedRoot
    Elkies28.K28Q066.datum146.exponent Elkies28.K28Q066.datum147.exponent Elkies28.K28Q066.datum148.exponent
    Elkies28.K28Q066.datum146.root Elkies28.K28Q066.datum147.root Elkies28.K28Q066.datum148.root
    43963 43964 43965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum146 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum146 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum146 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum147 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum147 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum147 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum148 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum148 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140999) =
      [(43963, 2), (43964, 2), (43965, 2)])

/-- Fully split scalar CSR row 141000, above 533249. -/
theorem row_141000 : ordinaryPi (FullData.A.row (141000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533249) := ⟨Elkies28.K28Q066.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141000 : Fin 149155) 533249
    Elkies28.K28Q066.datum150.translatedRoot Elkies28.K28Q066.datum151.translatedRoot Elkies28.K28Q066.datum152.translatedRoot
    Elkies28.K28Q066.datum150.exponent Elkies28.K28Q066.datum151.exponent Elkies28.K28Q066.datum152.exponent
    Elkies28.K28Q066.datum150.root Elkies28.K28Q066.datum151.root Elkies28.K28Q066.datum152.root
    43967 43968 43969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum150 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum150 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum151 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum151 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum151 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum152 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum152 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum152 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141000) =
      [(43967, 2), (43968, 2), (43969, 2)])

/-- Fully split scalar CSR row 141001, above 533263. -/
theorem row_141001 : ordinaryPi (FullData.A.row (141001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533263) := ⟨Elkies28.K28Q066.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141001 : Fin 149155) 533263
    Elkies28.K28Q066.datum154.translatedRoot Elkies28.K28Q066.datum155.translatedRoot Elkies28.K28Q066.datum156.translatedRoot
    Elkies28.K28Q066.datum154.exponent Elkies28.K28Q066.datum155.exponent Elkies28.K28Q066.datum156.exponent
    Elkies28.K28Q066.datum154.root Elkies28.K28Q066.datum155.root Elkies28.K28Q066.datum156.root
    43971 43972 43973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum154 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum154 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum154 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum155 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum155 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum156 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum156 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141001) =
      [(43971, 2), (43972, 2), (43973, 2)])

/-- Fully split scalar CSR row 141002, above 533389. -/
theorem row_141002 : ordinaryPi (FullData.A.row (141002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533389) := ⟨Elkies28.K28Q066.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141002 : Fin 149155) 533389
    Elkies28.K28Q066.datum161.translatedRoot Elkies28.K28Q066.datum162.translatedRoot Elkies28.K28Q066.datum163.translatedRoot
    Elkies28.K28Q066.datum161.exponent Elkies28.K28Q066.datum162.exponent Elkies28.K28Q066.datum163.exponent
    Elkies28.K28Q066.datum161.root Elkies28.K28Q066.datum162.root Elkies28.K28Q066.datum163.root
    43978 43979 43980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum161 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum161 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum162 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum162 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum163 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum163 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141002) =
      [(43978, 2), (43979, 2), (43980, 2)])

/-- Fully split scalar CSR row 141003, above 533453. -/
theorem row_141003 : ordinaryPi (FullData.A.row (141003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533453) := ⟨Elkies28.K28Q066.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141003 : Fin 149155) 533453
    Elkies28.K28Q066.datum167.translatedRoot Elkies28.K28Q066.datum168.translatedRoot Elkies28.K28Q066.datum169.translatedRoot
    Elkies28.K28Q066.datum167.exponent Elkies28.K28Q066.datum168.exponent Elkies28.K28Q066.datum169.exponent
    Elkies28.K28Q066.datum167.root Elkies28.K28Q066.datum168.root Elkies28.K28Q066.datum169.root
    43984 43985 43986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum167 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum167 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum167 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum168 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum168 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum168 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum169 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum169 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141003) =
      [(43984, 2), (43985, 2), (43986, 2)])

/-- Fully split scalar CSR row 141004, above 533543. -/
theorem row_141004 : ordinaryPi (FullData.A.row (141004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533543) := ⟨Elkies28.K28Q066.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141004 : Fin 149155) 533543
    Elkies28.K28Q066.datum170.translatedRoot Elkies28.K28Q066.datum171.translatedRoot Elkies28.K28Q066.datum172.translatedRoot
    Elkies28.K28Q066.datum170.exponent Elkies28.K28Q066.datum171.exponent Elkies28.K28Q066.datum172.exponent
    Elkies28.K28Q066.datum170.root Elkies28.K28Q066.datum171.root Elkies28.K28Q066.datum172.root
    43987 43988 43989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum170 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum170 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum171 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum171 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum171 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum172 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum172 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum172 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141004) =
      [(43987, 2), (43988, 2), (43989, 2)])

/-- Fully split scalar CSR row 141005, above 533573. -/
theorem row_141005 : ordinaryPi (FullData.A.row (141005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533573) := ⟨Elkies28.K28Q066.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141005 : Fin 149155) 533573
    Elkies28.K28Q066.datum174.translatedRoot Elkies28.K28Q066.datum175.translatedRoot Elkies28.K28Q066.datum176.translatedRoot
    Elkies28.K28Q066.datum174.exponent Elkies28.K28Q066.datum175.exponent Elkies28.K28Q066.datum176.exponent
    Elkies28.K28Q066.datum174.root Elkies28.K28Q066.datum175.root Elkies28.K28Q066.datum176.root
    43991 43992 43993
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum174 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum174 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum174 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum175 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum175 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum176 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum176 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum176 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43993, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141005) =
      [(43991, 2), (43992, 2), (43993, 2)])

/-- Fully split scalar CSR row 141006, above 533593. -/
theorem row_141006 : ordinaryPi (FullData.A.row (141006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533593) := ⟨Elkies28.K28Q066.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141006 : Fin 149155) 533593
    Elkies28.K28Q066.datum178.translatedRoot Elkies28.K28Q066.datum179.translatedRoot Elkies28.K28Q066.datum180.translatedRoot
    Elkies28.K28Q066.datum178.exponent Elkies28.K28Q066.datum179.exponent Elkies28.K28Q066.datum180.exponent
    Elkies28.K28Q066.datum178.root Elkies28.K28Q066.datum179.root Elkies28.K28Q066.datum180.root
    43995 43996 43997
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum178 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum178 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum179 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum179 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum180 ∈ Elkies28.K28C219.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum180 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43997, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141006) =
      [(43995, 2), (43996, 2), (43997, 2)])

/-- Fully split scalar CSR row 141007, above 533671. -/
theorem row_141007 : ordinaryPi (FullData.A.row (141007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533671) := ⟨Elkies28.K28Q066.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141007 : Fin 149155) 533671
    Elkies28.K28Q066.datum183.translatedRoot Elkies28.K28Q066.datum184.translatedRoot Elkies28.K28Q066.datum185.translatedRoot
    Elkies28.K28Q066.datum183.exponent Elkies28.K28Q066.datum184.exponent Elkies28.K28Q066.datum185.exponent
    Elkies28.K28Q066.datum183.root Elkies28.K28Q066.datum184.root Elkies28.K28Q066.datum185.root
    44000 44001 44002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum183 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum183 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum183 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum184 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum184 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum184 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum185 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum185 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum185 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141007) =
      [(44000, 2), (44001, 2), (44002, 2)])

/-- Fully split scalar CSR row 141008, above 533921. -/
theorem row_141008 : ordinaryPi (FullData.A.row (141008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533921) := ⟨Elkies28.K28Q066.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141008 : Fin 149155) 533921
    Elkies28.K28Q066.datum199.translatedRoot Elkies28.K28Q066.datum200.translatedRoot Elkies28.K28Q066.datum201.translatedRoot
    Elkies28.K28Q066.datum199.exponent Elkies28.K28Q066.datum200.exponent Elkies28.K28Q066.datum201.exponent
    Elkies28.K28Q066.datum199.root Elkies28.K28Q066.datum200.root Elkies28.K28Q066.datum201.root
    44016 44017 44018
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum199 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum199 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum199 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum200 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum200 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum200 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum201 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum201 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum201 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44018, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141008) =
      [(44016, 2), (44017, 2), (44018, 2)])

/-- Fully split scalar CSR row 141009, above 533963. -/
theorem row_141009 : ordinaryPi (FullData.A.row (141009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533963) := ⟨Elkies28.K28Q066.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141009 : Fin 149155) 533963
    Elkies28.K28Q066.datum203.translatedRoot Elkies28.K28Q066.datum204.translatedRoot Elkies28.K28Q066.datum205.translatedRoot
    Elkies28.K28Q066.datum203.exponent Elkies28.K28Q066.datum204.exponent Elkies28.K28Q066.datum205.exponent
    Elkies28.K28Q066.datum203.root Elkies28.K28Q066.datum204.root Elkies28.K28Q066.datum205.root
    44020 44021 44022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum203 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum203 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum204 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum204 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum205 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum205 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141009) =
      [(44020, 2), (44021, 2), (44022, 2)])

/-- Fully split scalar CSR row 141010, above 533993. -/
theorem row_141010 : ordinaryPi (FullData.A.row (141010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 533993) := ⟨Elkies28.K28Q066.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141010 : Fin 149155) 533993
    Elkies28.K28Q066.datum207.translatedRoot Elkies28.K28Q066.datum208.translatedRoot Elkies28.K28Q066.datum209.translatedRoot
    Elkies28.K28Q066.datum207.exponent Elkies28.K28Q066.datum208.exponent Elkies28.K28Q066.datum209.exponent
    Elkies28.K28Q066.datum207.root Elkies28.K28Q066.datum208.root Elkies28.K28Q066.datum209.root
    44024 44025 44026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum207 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum207 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum208 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum208 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum209 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum209 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141010) =
      [(44024, 2), (44025, 2), (44026, 2)])

/-- Fully split scalar CSR row 141011, above 534073. -/
theorem row_141011 : ordinaryPi (FullData.A.row (141011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 534073) := ⟨Elkies28.K28Q066.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141011 : Fin 149155) 534073
    Elkies28.K28Q066.datum217.translatedRoot Elkies28.K28Q066.datum218.translatedRoot Elkies28.K28Q066.datum219.translatedRoot
    Elkies28.K28Q066.datum217.exponent Elkies28.K28Q066.datum218.exponent Elkies28.K28Q066.datum219.exponent
    Elkies28.K28Q066.datum217.root Elkies28.K28Q066.datum218.root Elkies28.K28Q066.datum219.root
    44034 44035 44036
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum217 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum217 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum218 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum218 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum218 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum219 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum219 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44036, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141011) =
      [(44034, 2), (44035, 2), (44036, 2)])

/-- Fully split scalar CSR row 141012, above 534283. -/
theorem row_141012 : ordinaryPi (FullData.A.row (141012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 534283) := ⟨Elkies28.K28Q066.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141012 : Fin 149155) 534283
    Elkies28.K28Q066.datum227.translatedRoot Elkies28.K28Q066.datum228.translatedRoot Elkies28.K28Q066.datum229.translatedRoot
    Elkies28.K28Q066.datum227.exponent Elkies28.K28Q066.datum228.exponent Elkies28.K28Q066.datum229.exponent
    Elkies28.K28Q066.datum227.root Elkies28.K28Q066.datum228.root Elkies28.K28Q066.datum229.root
    44044 44045 44046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum227 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum227 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum227 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum228 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum228 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum229 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum229 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum229 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141012) =
      [(44044, 2), (44045, 2), (44046, 2)])

/-- Fully split scalar CSR row 141013, above 534407. -/
theorem row_141013 : ordinaryPi (FullData.A.row (141013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 534407) := ⟨Elkies28.K28Q066.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141013 : Fin 149155) 534407
    Elkies28.K28Q066.datum236.translatedRoot Elkies28.K28Q066.datum237.translatedRoot Elkies28.K28Q066.datum238.translatedRoot
    Elkies28.K28Q066.datum236.exponent Elkies28.K28Q066.datum237.exponent Elkies28.K28Q066.datum238.exponent
    Elkies28.K28Q066.datum236.root Elkies28.K28Q066.datum237.root Elkies28.K28Q066.datum238.root
    44053 44054 44055
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum236 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum236 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum237 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum237 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum238 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum238 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44055, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141013) =
      [(44053, 2), (44054, 2), (44055, 2)])

/-- Fully split scalar CSR row 141014, above 534431. -/
theorem row_141014 : ordinaryPi (FullData.A.row (141014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 534431) := ⟨Elkies28.K28Q066.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141014 : Fin 149155) 534431
    Elkies28.K28Q066.datum239.translatedRoot Elkies28.K28Q066.datum240.translatedRoot Elkies28.K28Q066.datum241.translatedRoot
    Elkies28.K28Q066.datum239.exponent Elkies28.K28Q066.datum240.exponent Elkies28.K28Q066.datum241.exponent
    Elkies28.K28Q066.datum239.root Elkies28.K28Q066.datum240.root Elkies28.K28Q066.datum241.root
    44056 44057 44058
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum239 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum239 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum240 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum240 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum240 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum241 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum241 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum241 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44058, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141014) =
      [(44056, 2), (44057, 2), (44058, 2)])

/-- Fully split scalar CSR row 141015, above 534491. -/
theorem row_141015 : ordinaryPi (FullData.A.row (141015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 534491) := ⟨Elkies28.K28Q066.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141015 : Fin 149155) 534491
    Elkies28.K28Q066.datum242.translatedRoot Elkies28.K28Q066.datum243.translatedRoot Elkies28.K28Q066.datum244.translatedRoot
    Elkies28.K28Q066.datum242.exponent Elkies28.K28Q066.datum243.exponent Elkies28.K28Q066.datum244.exponent
    Elkies28.K28Q066.datum242.root Elkies28.K28Q066.datum243.root Elkies28.K28Q066.datum244.root
    44059 44060 44061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum242 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum242 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum242 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum243 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum243 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum244 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum244 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum244 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141015) =
      [(44059, 2), (44060, 2), (44061, 2)])

/-- Fully split scalar CSR row 141016, above 534529. -/
theorem row_141016 : ordinaryPi (FullData.A.row (141016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 534529) := ⟨Elkies28.K28Q066.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141016 : Fin 149155) 534529
    Elkies28.K28Q066.datum246.translatedRoot Elkies28.K28Q066.datum247.translatedRoot Elkies28.K28Q066.datum248.translatedRoot
    Elkies28.K28Q066.datum246.exponent Elkies28.K28Q066.datum247.exponent Elkies28.K28Q066.datum248.exponent
    Elkies28.K28Q066.datum246.root Elkies28.K28Q066.datum247.root Elkies28.K28Q066.datum248.root
    44063 44064 44065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum246 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum246 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum247 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum247 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum248 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum248 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum248 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141016) =
      [(44063, 2), (44064, 2), (44065, 2)])

/-- Fully split scalar CSR row 141017, above 534601. -/
theorem row_141017 : ordinaryPi (FullData.A.row (141017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 534601) := ⟨Elkies28.K28Q066.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141017 : Fin 149155) 534601
    Elkies28.K28Q066.datum252.translatedRoot Elkies28.K28Q066.datum253.translatedRoot Elkies28.K28Q066.datum254.translatedRoot
    Elkies28.K28Q066.datum252.exponent Elkies28.K28Q066.datum253.exponent Elkies28.K28Q066.datum254.exponent
    Elkies28.K28Q066.datum252.root Elkies28.K28Q066.datum253.root Elkies28.K28Q066.datum254.root
    44069 44070 44071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum252 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum252 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum252 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum253 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum253 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum253 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum254 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum254 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141017) =
      [(44069, 2), (44070, 2), (44071, 2)])

/-- Fully split scalar CSR row 141018, above 534889. -/
theorem row_141018 : ordinaryPi (FullData.A.row (141018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 534889) := ⟨Elkies28.K28Q066.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141018 : Fin 149155) 534889
    Elkies28.K28Q066.datum267.translatedRoot Elkies28.K28Q066.datum268.translatedRoot Elkies28.K28Q066.datum269.translatedRoot
    Elkies28.K28Q066.datum267.exponent Elkies28.K28Q066.datum268.exponent Elkies28.K28Q066.datum269.exponent
    Elkies28.K28Q066.datum267.root Elkies28.K28Q066.datum268.root Elkies28.K28Q066.datum269.root
    44084 44085 44086
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum267 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum267 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum267 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum268 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum268 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum269 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum269 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum269 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44086, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141018) =
      [(44084, 2), (44085, 2), (44086, 2)])

/-- Fully split scalar CSR row 141019, above 535061. -/
theorem row_141019 : ordinaryPi (FullData.A.row (141019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 535061) := ⟨Elkies28.K28Q066.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141019 : Fin 149155) 535061
    Elkies28.K28Q066.datum274.translatedRoot Elkies28.K28Q066.datum275.translatedRoot Elkies28.K28Q066.datum276.translatedRoot
    Elkies28.K28Q066.datum274.exponent Elkies28.K28Q066.datum275.exponent Elkies28.K28Q066.datum276.exponent
    Elkies28.K28Q066.datum274.root Elkies28.K28Q066.datum275.root Elkies28.K28Q066.datum276.root
    44091 44092 44093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum274 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum274 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum275 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum275 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum276 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum276 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141019) =
      [(44091, 2), (44092, 2), (44093, 2)])

/-- Fully split scalar CSR row 141020, above 535151. -/
theorem row_141020 : ordinaryPi (FullData.A.row (141020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 535151) := ⟨Elkies28.K28Q066.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141020 : Fin 149155) 535151
    Elkies28.K28Q066.datum279.translatedRoot Elkies28.K28Q066.datum280.translatedRoot Elkies28.K28Q066.datum281.translatedRoot
    Elkies28.K28Q066.datum279.exponent Elkies28.K28Q066.datum280.exponent Elkies28.K28Q066.datum281.exponent
    Elkies28.K28Q066.datum279.root Elkies28.K28Q066.datum280.root Elkies28.K28Q066.datum281.root
    44096 44097 44098
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum279 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum279 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum279 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum280 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum280 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum280 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum281 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum281 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum281 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44098, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141020) =
      [(44096, 2), (44097, 2), (44098, 2)])

/-- Fully split scalar CSR row 141021, above 535181. -/
theorem row_141021 : ordinaryPi (FullData.A.row (141021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 535181) := ⟨Elkies28.K28Q066.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141021 : Fin 149155) 535181
    Elkies28.K28Q066.datum284.translatedRoot Elkies28.K28Q066.datum285.translatedRoot Elkies28.K28Q066.datum286.translatedRoot
    Elkies28.K28Q066.datum284.exponent Elkies28.K28Q066.datum285.exponent Elkies28.K28Q066.datum286.exponent
    Elkies28.K28Q066.datum284.root Elkies28.K28Q066.datum285.root Elkies28.K28Q066.datum286.root
    44101 44102 44103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum284 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum284 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum284 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum285 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum285 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum285 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum286 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum286 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141021) =
      [(44101, 2), (44102, 2), (44103, 2)])

/-- Fully split scalar CSR row 141022, above 535361. -/
theorem row_141022 : ordinaryPi (FullData.A.row (141022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 535361) := ⟨Elkies28.K28Q066.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141022 : Fin 149155) 535361
    Elkies28.K28Q066.datum297.translatedRoot Elkies28.K28Q066.datum298.translatedRoot Elkies28.K28Q066.datum299.translatedRoot
    Elkies28.K28Q066.datum297.exponent Elkies28.K28Q066.datum298.exponent Elkies28.K28Q066.datum299.exponent
    Elkies28.K28Q066.datum297.root Elkies28.K28Q066.datum298.root Elkies28.K28Q066.datum299.root
    44114 44115 44116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum297 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum297 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum297 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum298 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum298 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum298 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum299 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum299 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141022) =
      [(44114, 2), (44115, 2), (44116, 2)])

/-- Fully split scalar CSR row 141023, above 535499. -/
theorem row_141023 : ordinaryPi (FullData.A.row (141023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 535499) := ⟨Elkies28.K28Q066.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141023 : Fin 149155) 535499
    Elkies28.K28Q066.datum305.translatedRoot Elkies28.K28Q066.datum306.translatedRoot Elkies28.K28Q066.datum307.translatedRoot
    Elkies28.K28Q066.datum305.exponent Elkies28.K28Q066.datum306.exponent Elkies28.K28Q066.datum307.exponent
    Elkies28.K28Q066.datum305.root Elkies28.K28Q066.datum306.root Elkies28.K28Q066.datum307.root
    44122 44123 44124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum305 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum305 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum306 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum306 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum307 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum307 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141023) =
      [(44122, 2), (44123, 2), (44124, 2)])

/-- Fully split scalar CSR row 141024, above 535589. -/
theorem row_141024 : ordinaryPi (FullData.A.row (141024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 535589) := ⟨Elkies28.K28Q066.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141024 : Fin 149155) 535589
    Elkies28.K28Q066.datum312.translatedRoot Elkies28.K28Q066.datum313.translatedRoot Elkies28.K28Q066.datum314.translatedRoot
    Elkies28.K28Q066.datum312.exponent Elkies28.K28Q066.datum313.exponent Elkies28.K28Q066.datum314.exponent
    Elkies28.K28Q066.datum312.root Elkies28.K28Q066.datum313.root Elkies28.K28Q066.datum314.root
    44129 44130 44131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum312 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum312 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum313 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum313 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum314 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum314 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum314 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141024) =
      [(44129, 2), (44130, 2), (44131, 2)])

/-- Fully split scalar CSR row 141025, above 535607. -/
theorem row_141025 : ordinaryPi (FullData.A.row (141025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 535607) := ⟨Elkies28.K28Q066.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141025 : Fin 149155) 535607
    Elkies28.K28Q066.datum315.translatedRoot Elkies28.K28Q066.datum316.translatedRoot Elkies28.K28Q066.datum317.translatedRoot
    Elkies28.K28Q066.datum315.exponent Elkies28.K28Q066.datum316.exponent Elkies28.K28Q066.datum317.exponent
    Elkies28.K28Q066.datum315.root Elkies28.K28Q066.datum316.root Elkies28.K28Q066.datum317.root
    44132 44133 44134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum315 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum315 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum315 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum316 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum316 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum316 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum317 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum317 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141025) =
      [(44132, 2), (44133, 2), (44134, 2)])

/-- Fully split scalar CSR row 141026, above 535637. -/
theorem row_141026 : ordinaryPi (FullData.A.row (141026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 535637) := ⟨Elkies28.K28Q066.datum319.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141026 : Fin 149155) 535637
    Elkies28.K28Q066.datum319.translatedRoot Elkies28.K28Q066.datum320.translatedRoot Elkies28.K28Q066.datum321.translatedRoot
    Elkies28.K28Q066.datum319.exponent Elkies28.K28Q066.datum320.exponent Elkies28.K28Q066.datum321.exponent
    Elkies28.K28Q066.datum319.root Elkies28.K28Q066.datum320.root Elkies28.K28Q066.datum321.root
    44136 44137 44138
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum319 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum319 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum320 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum320 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum321 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum321 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum321 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44138, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141026) =
      [(44136, 2), (44137, 2), (44138, 2)])

/-- Fully split scalar CSR row 141027, above 535697. -/
theorem row_141027 : ordinaryPi (FullData.A.row (141027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 535697) := ⟨Elkies28.K28Q066.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141027 : Fin 149155) 535697
    Elkies28.K28Q066.datum323.translatedRoot Elkies28.K28Q066.datum324.translatedRoot Elkies28.K28Q066.datum325.translatedRoot
    Elkies28.K28Q066.datum323.exponent Elkies28.K28Q066.datum324.exponent Elkies28.K28Q066.datum325.exponent
    Elkies28.K28Q066.datum323.root Elkies28.K28Q066.datum324.root Elkies28.K28Q066.datum325.root
    44140 44141 44142
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum323 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum323 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum323 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum324 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum324 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum324 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum325 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum325 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum325 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44142, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141027) =
      [(44140, 2), (44141, 2), (44142, 2)])

/-- Fully split scalar CSR row 141028, above 535771. -/
theorem row_141028 : ordinaryPi (FullData.A.row (141028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 535771) := ⟨Elkies28.K28Q066.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141028 : Fin 149155) 535771
    Elkies28.K28Q066.datum331.translatedRoot Elkies28.K28Q066.datum332.translatedRoot Elkies28.K28Q066.datum333.translatedRoot
    Elkies28.K28Q066.datum331.exponent Elkies28.K28Q066.datum332.exponent Elkies28.K28Q066.datum333.exponent
    Elkies28.K28Q066.datum331.root Elkies28.K28Q066.datum332.root Elkies28.K28Q066.datum333.root
    44148 44149 44150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum331 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum331 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum332 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum332 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum333 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum333 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum333 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141028) =
      [(44148, 2), (44149, 2), (44150, 2)])

/-- Fully split scalar CSR row 141029, above 535861. -/
theorem row_141029 : ordinaryPi (FullData.A.row (141029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 535861) := ⟨Elkies28.K28Q066.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141029 : Fin 149155) 535861
    Elkies28.K28Q066.datum338.translatedRoot Elkies28.K28Q066.datum339.translatedRoot Elkies28.K28Q066.datum340.translatedRoot
    Elkies28.K28Q066.datum338.exponent Elkies28.K28Q066.datum339.exponent Elkies28.K28Q066.datum340.exponent
    Elkies28.K28Q066.datum338.root Elkies28.K28Q066.datum339.root Elkies28.K28Q066.datum340.root
    44155 44156 44157
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum338 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum338 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum338 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum339 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum339 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum339 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum340 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum340 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44157, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141029) =
      [(44155, 2), (44156, 2), (44157, 2)])

/-- Fully split scalar CSR row 141030, above 536017. -/
theorem row_141030 : ordinaryPi (FullData.A.row (141030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536017) := ⟨Elkies28.K28Q066.datum345.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141030 : Fin 149155) 536017
    Elkies28.K28Q066.datum345.translatedRoot Elkies28.K28Q066.datum346.translatedRoot Elkies28.K28Q066.datum347.translatedRoot
    Elkies28.K28Q066.datum345.exponent Elkies28.K28Q066.datum346.exponent Elkies28.K28Q066.datum347.exponent
    Elkies28.K28Q066.datum345.root Elkies28.K28Q066.datum346.root Elkies28.K28Q066.datum347.root
    44162 44163 44164
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum345 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum345 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum346 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum346 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum346 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum347 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum347 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum347 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44164, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141030) =
      [(44162, 2), (44163, 2), (44164, 2)])

/-- Fully split scalar CSR row 141031, above 536023. -/
theorem row_141031 : ordinaryPi (FullData.A.row (141031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536023) := ⟨Elkies28.K28Q066.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141031 : Fin 149155) 536023
    Elkies28.K28Q066.datum348.translatedRoot Elkies28.K28Q066.datum349.translatedRoot Elkies28.K28Q066.datum350.translatedRoot
    Elkies28.K28Q066.datum348.exponent Elkies28.K28Q066.datum349.exponent Elkies28.K28Q066.datum350.exponent
    Elkies28.K28Q066.datum348.root Elkies28.K28Q066.datum349.root Elkies28.K28Q066.datum350.root
    44165 44166 44167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum348 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum348 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum349 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum349 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum350 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum350 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum350 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141031) =
      [(44165, 2), (44166, 2), (44167, 2)])

/-- Fully split scalar CSR row 141032, above 536267. -/
theorem row_141032 : ordinaryPi (FullData.A.row (141032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536267) := ⟨Elkies28.K28Q066.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141032 : Fin 149155) 536267
    Elkies28.K28Q066.datum361.translatedRoot Elkies28.K28Q066.datum362.translatedRoot Elkies28.K28Q066.datum363.translatedRoot
    Elkies28.K28Q066.datum361.exponent Elkies28.K28Q066.datum362.exponent Elkies28.K28Q066.datum363.exponent
    Elkies28.K28Q066.datum361.root Elkies28.K28Q066.datum362.root Elkies28.K28Q066.datum363.root
    44178 44179 44180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum361 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum361 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum362 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum362 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum362 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum363 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum363 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141032) =
      [(44178, 2), (44179, 2), (44180, 2)])

/-- Fully split scalar CSR row 141033, above 536273. -/
theorem row_141033 : ordinaryPi (FullData.A.row (141033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536273) := ⟨Elkies28.K28Q066.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141033 : Fin 149155) 536273
    Elkies28.K28Q066.datum364.translatedRoot Elkies28.K28Q066.datum365.translatedRoot Elkies28.K28Q066.datum366.translatedRoot
    Elkies28.K28Q066.datum364.exponent Elkies28.K28Q066.datum365.exponent Elkies28.K28Q066.datum366.exponent
    Elkies28.K28Q066.datum364.root Elkies28.K28Q066.datum365.root Elkies28.K28Q066.datum366.root
    44181 44182 44183
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum364 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum364 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum365 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum365 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum366 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum366 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum366 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44183, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141033) =
      [(44181, 2), (44182, 2), (44183, 2)])

/-- Fully split scalar CSR row 141034, above 536293. -/
theorem row_141034 : ordinaryPi (FullData.A.row (141034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536293) := ⟨Elkies28.K28Q066.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141034 : Fin 149155) 536293
    Elkies28.K28Q066.datum368.translatedRoot Elkies28.K28Q066.datum369.translatedRoot Elkies28.K28Q066.datum370.translatedRoot
    Elkies28.K28Q066.datum368.exponent Elkies28.K28Q066.datum369.exponent Elkies28.K28Q066.datum370.exponent
    Elkies28.K28Q066.datum368.root Elkies28.K28Q066.datum369.root Elkies28.K28Q066.datum370.root
    44185 44186 44187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum368 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum368 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum369 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum369 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum370 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum370 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141034) =
      [(44185, 2), (44186, 2), (44187, 2)])

/-- Fully split scalar CSR row 141035, above 536311. -/
theorem row_141035 : ordinaryPi (FullData.A.row (141035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536311) := ⟨Elkies28.K28Q066.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141035 : Fin 149155) 536311
    Elkies28.K28Q066.datum371.translatedRoot Elkies28.K28Q066.datum372.translatedRoot Elkies28.K28Q066.datum373.translatedRoot
    Elkies28.K28Q066.datum371.exponent Elkies28.K28Q066.datum372.exponent Elkies28.K28Q066.datum373.exponent
    Elkies28.K28Q066.datum371.root Elkies28.K28Q066.datum372.root Elkies28.K28Q066.datum373.root
    44188 44189 44190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum371 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum371 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum371 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum372 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum372 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum372 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum373 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum373 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum373 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141035) =
      [(44188, 2), (44189, 2), (44190, 2)])

/-- Fully split scalar CSR row 141036, above 536453. -/
theorem row_141036 : ordinaryPi (FullData.A.row (141036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536453) := ⟨Elkies28.K28Q066.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141036 : Fin 149155) 536453
    Elkies28.K28Q066.datum380.translatedRoot Elkies28.K28Q066.datum381.translatedRoot Elkies28.K28Q066.datum382.translatedRoot
    Elkies28.K28Q066.datum380.exponent Elkies28.K28Q066.datum381.exponent Elkies28.K28Q066.datum382.exponent
    Elkies28.K28Q066.datum380.root Elkies28.K28Q066.datum381.root Elkies28.K28Q066.datum382.root
    44197 44198 44199
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum380 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum380 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum380 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum381 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum381 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum381 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum382 ∈ Elkies28.K28C220.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum382 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum382 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44199, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141036) =
      [(44197, 2), (44198, 2), (44199, 2)])

/-- Fully split scalar CSR row 141037, above 536491. -/
theorem row_141037 : ordinaryPi (FullData.A.row (141037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536491) := ⟨Elkies28.K28Q066.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141037 : Fin 149155) 536491
    Elkies28.K28Q066.datum386.translatedRoot Elkies28.K28Q066.datum387.translatedRoot Elkies28.K28Q066.datum388.translatedRoot
    Elkies28.K28Q066.datum386.exponent Elkies28.K28Q066.datum387.exponent Elkies28.K28Q066.datum388.exponent
    Elkies28.K28Q066.datum386.root Elkies28.K28Q066.datum387.root Elkies28.K28Q066.datum388.root
    44203 44204 44205
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum386 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum386 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum386 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum387 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum387 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum387 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum388 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum388 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum388 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44205, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141037) =
      [(44203, 2), (44204, 2), (44205, 2)])

/-- Fully split scalar CSR row 141038, above 536509. -/
theorem row_141038 : ordinaryPi (FullData.A.row (141038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536509) := ⟨Elkies28.K28Q066.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141038 : Fin 149155) 536509
    Elkies28.K28Q066.datum389.translatedRoot Elkies28.K28Q066.datum390.translatedRoot Elkies28.K28Q066.datum391.translatedRoot
    Elkies28.K28Q066.datum389.exponent Elkies28.K28Q066.datum390.exponent Elkies28.K28Q066.datum391.exponent
    Elkies28.K28Q066.datum389.root Elkies28.K28Q066.datum390.root Elkies28.K28Q066.datum391.root
    44206 44207 44208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum389 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum389 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum389 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum390 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum390 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum391 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum391 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141038) =
      [(44206, 2), (44207, 2), (44208, 2)])

/-- Fully split scalar CSR row 141039, above 536609. -/
theorem row_141039 : ordinaryPi (FullData.A.row (141039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536609) := ⟨Elkies28.K28Q066.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141039 : Fin 149155) 536609
    Elkies28.K28Q066.datum396.translatedRoot Elkies28.K28Q066.datum397.translatedRoot Elkies28.K28Q066.datum398.translatedRoot
    Elkies28.K28Q066.datum396.exponent Elkies28.K28Q066.datum397.exponent Elkies28.K28Q066.datum398.exponent
    Elkies28.K28Q066.datum396.root Elkies28.K28Q066.datum397.root Elkies28.K28Q066.datum398.root
    44213 44214 44215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum396 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum396 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum396 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum397 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum397 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum397 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum398 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum398 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum398 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141039) =
      [(44213, 2), (44214, 2), (44215, 2)])

/-- Fully split scalar CSR row 141040, above 536671. -/
theorem row_141040 : ordinaryPi (FullData.A.row (141040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536671) := ⟨Elkies28.K28Q067.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141040 : Fin 149155) 536671
    Elkies28.K28Q067.datum000.translatedRoot Elkies28.K28Q067.datum001.translatedRoot Elkies28.K28Q067.datum002.translatedRoot
    Elkies28.K28Q067.datum000.exponent Elkies28.K28Q067.datum001.exponent Elkies28.K28Q067.datum002.exponent
    Elkies28.K28Q067.datum000.root Elkies28.K28Q067.datum001.root Elkies28.K28Q067.datum002.root
    44217 44218 44219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum000 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum000 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum000 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum001 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum001 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum001 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum002 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum002 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum002 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141040) =
      [(44217, 2), (44218, 2), (44219, 2)])

/-- Fully split scalar CSR row 141041, above 536687. -/
theorem row_141041 : ordinaryPi (FullData.A.row (141041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536687) := ⟨Elkies28.K28Q067.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141041 : Fin 149155) 536687
    Elkies28.K28Q067.datum004.translatedRoot Elkies28.K28Q067.datum005.translatedRoot Elkies28.K28Q067.datum006.translatedRoot
    Elkies28.K28Q067.datum004.exponent Elkies28.K28Q067.datum005.exponent Elkies28.K28Q067.datum006.exponent
    Elkies28.K28Q067.datum004.root Elkies28.K28Q067.datum005.root Elkies28.K28Q067.datum006.root
    44221 44222 44223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum004 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum004 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum004 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum005 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum005 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum005 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum006 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum006 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum006 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141041) =
      [(44221, 2), (44222, 2), (44223, 2)])

/-- Fully split scalar CSR row 141042, above 536749. -/
theorem row_141042 : ordinaryPi (FullData.A.row (141042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536749) := ⟨Elkies28.K28Q067.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141042 : Fin 149155) 536749
    Elkies28.K28Q067.datum008.translatedRoot Elkies28.K28Q067.datum009.translatedRoot Elkies28.K28Q067.datum010.translatedRoot
    Elkies28.K28Q067.datum008.exponent Elkies28.K28Q067.datum009.exponent Elkies28.K28Q067.datum010.exponent
    Elkies28.K28Q067.datum008.root Elkies28.K28Q067.datum009.root Elkies28.K28Q067.datum010.root
    44225 44226 44227
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum008 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum008 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum008 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum009 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum009 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum009 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum010 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum010 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum010 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44227, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141042) =
      [(44225, 2), (44226, 2), (44227, 2)])

/-- Fully split scalar CSR row 141043, above 536771. -/
theorem row_141043 : ordinaryPi (FullData.A.row (141043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536771) := ⟨Elkies28.K28Q067.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141043 : Fin 149155) 536771
    Elkies28.K28Q067.datum011.translatedRoot Elkies28.K28Q067.datum012.translatedRoot Elkies28.K28Q067.datum013.translatedRoot
    Elkies28.K28Q067.datum011.exponent Elkies28.K28Q067.datum012.exponent Elkies28.K28Q067.datum013.exponent
    Elkies28.K28Q067.datum011.root Elkies28.K28Q067.datum012.root Elkies28.K28Q067.datum013.root
    44228 44229 44230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum011 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum011 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum011 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum012 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum012 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum012 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum013 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum013 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum013 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141043) =
      [(44228, 2), (44229, 2), (44230, 2)])

/-- Fully split scalar CSR row 141044, above 536791. -/
theorem row_141044 : ordinaryPi (FullData.A.row (141044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536791) := ⟨Elkies28.K28Q067.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141044 : Fin 149155) 536791
    Elkies28.K28Q067.datum016.translatedRoot Elkies28.K28Q067.datum017.translatedRoot Elkies28.K28Q067.datum018.translatedRoot
    Elkies28.K28Q067.datum016.exponent Elkies28.K28Q067.datum017.exponent Elkies28.K28Q067.datum018.exponent
    Elkies28.K28Q067.datum016.root Elkies28.K28Q067.datum017.root Elkies28.K28Q067.datum018.root
    44233 44234 44235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum016 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum016 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum016 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum017 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum017 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum017 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum018 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum018 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum018 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141044) =
      [(44233, 2), (44234, 2), (44235, 2)])

/-- Fully split scalar CSR row 141045, above 536947. -/
theorem row_141045 : ordinaryPi (FullData.A.row (141045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 536947) := ⟨Elkies28.K28Q067.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141045 : Fin 149155) 536947
    Elkies28.K28Q067.datum029.translatedRoot Elkies28.K28Q067.datum030.translatedRoot Elkies28.K28Q067.datum031.translatedRoot
    Elkies28.K28Q067.datum029.exponent Elkies28.K28Q067.datum030.exponent Elkies28.K28Q067.datum031.exponent
    Elkies28.K28Q067.datum029.root Elkies28.K28Q067.datum030.root Elkies28.K28Q067.datum031.root
    44246 44247 44248
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum029 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum029 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum029 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum030 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum030 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum030 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum031 ∈ Elkies28.K28C221.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum031 ∈ Elkies28.K28T00N027.rawData := by
        rw [Elkies28.K28T00N027.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum031 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨44248, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141045) =
      [(44246, 2), (44247, 2), (44248, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
