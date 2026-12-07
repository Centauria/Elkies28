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
/-- Fully split scalar CSR row 136946, above 221317. -/
theorem row_136946 : ordinaryPi (FullData.A.row (136946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 221317) := ⟨Elkies28.K28Q005.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136946 : Fin 149155) 221317
    Elkies28.K28Q005.datum312.translatedRoot Elkies28.K28Q005.datum313.translatedRoot Elkies28.K28Q005.datum314.translatedRoot
    Elkies28.K28Q005.datum312.exponent Elkies28.K28Q005.datum313.exponent Elkies28.K28Q005.datum314.exponent
    Elkies28.K28Q005.datum312.root Elkies28.K28Q005.datum313.root Elkies28.K28Q005.datum314.root
    19729 19730 19731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum312 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum312 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum312 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum313 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum313 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum313 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum314 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum314 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum314 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136946) =
      [(19729, 2), (19730, 2), (19731, 2)])

/-- Fully split scalar CSR row 136947, above 221537. -/
theorem row_136947 : ordinaryPi (FullData.A.row (136947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 221537) := ⟨Elkies28.K28Q005.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136947 : Fin 149155) 221537
    Elkies28.K28Q005.datum323.translatedRoot Elkies28.K28Q005.datum324.translatedRoot Elkies28.K28Q005.datum325.translatedRoot
    Elkies28.K28Q005.datum323.exponent Elkies28.K28Q005.datum324.exponent Elkies28.K28Q005.datum325.exponent
    Elkies28.K28Q005.datum323.root Elkies28.K28Q005.datum324.root Elkies28.K28Q005.datum325.root
    19740 19741 19742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum323 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum323 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum323 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum324 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum324 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum324 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum325 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum325 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum325 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136947) =
      [(19740, 2), (19741, 2), (19742, 2)])

/-- Fully split scalar CSR row 136948, above 221581. -/
theorem row_136948 : ordinaryPi (FullData.A.row (136948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 221581) := ⟨Elkies28.K28Q005.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136948 : Fin 149155) 221581
    Elkies28.K28Q005.datum327.translatedRoot Elkies28.K28Q005.datum328.translatedRoot Elkies28.K28Q005.datum329.translatedRoot
    Elkies28.K28Q005.datum327.exponent Elkies28.K28Q005.datum328.exponent Elkies28.K28Q005.datum329.exponent
    Elkies28.K28Q005.datum327.root Elkies28.K28Q005.datum328.root Elkies28.K28Q005.datum329.root
    19744 19745 19746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum327 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum327 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum327 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum328 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum328 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum328 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum329 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum329 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum329 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136948) =
      [(19744, 2), (19745, 2), (19746, 2)])

/-- Fully split scalar CSR row 136949, above 221623. -/
theorem row_136949 : ordinaryPi (FullData.A.row (136949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 221623) := ⟨Elkies28.K28Q005.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136949 : Fin 149155) 221623
    Elkies28.K28Q005.datum330.translatedRoot Elkies28.K28Q005.datum331.translatedRoot Elkies28.K28Q005.datum332.translatedRoot
    Elkies28.K28Q005.datum330.exponent Elkies28.K28Q005.datum331.exponent Elkies28.K28Q005.datum332.exponent
    Elkies28.K28Q005.datum330.root Elkies28.K28Q005.datum331.root Elkies28.K28Q005.datum332.root
    19747 19748 19749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum330 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum330 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum330 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum331 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum331 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum331 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum332 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum332 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum332 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136949) =
      [(19747, 2), (19748, 2), (19749, 2)])

/-- Fully split scalar CSR row 136950, above 221723. -/
theorem row_136950 : ordinaryPi (FullData.A.row (136950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 221723) := ⟨Elkies28.K28Q005.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136950 : Fin 149155) 221723
    Elkies28.K28Q005.datum339.translatedRoot Elkies28.K28Q005.datum340.translatedRoot Elkies28.K28Q005.datum341.translatedRoot
    Elkies28.K28Q005.datum339.exponent Elkies28.K28Q005.datum340.exponent Elkies28.K28Q005.datum341.exponent
    Elkies28.K28Q005.datum339.root Elkies28.K28Q005.datum340.root Elkies28.K28Q005.datum341.root
    19756 19757 19758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum339 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum339 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum339 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum340 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum340 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum340 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum341 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum341 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum341 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136950) =
      [(19756, 2), (19757, 2), (19758, 2)])

/-- Fully split scalar CSR row 136951, above 221807. -/
theorem row_136951 : ordinaryPi (FullData.A.row (136951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 221807) := ⟨Elkies28.K28Q005.datum345.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136951 : Fin 149155) 221807
    Elkies28.K28Q005.datum345.translatedRoot Elkies28.K28Q005.datum346.translatedRoot Elkies28.K28Q005.datum347.translatedRoot
    Elkies28.K28Q005.datum345.exponent Elkies28.K28Q005.datum346.exponent Elkies28.K28Q005.datum347.exponent
    Elkies28.K28Q005.datum345.root Elkies28.K28Q005.datum346.root Elkies28.K28Q005.datum347.root
    19762 19763 19764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum345 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum345 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum345 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum346 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum346 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum346 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum347 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum347 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum347 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136951) =
      [(19762, 2), (19763, 2), (19764, 2)])

/-- Fully split scalar CSR row 136952, above 222059. -/
theorem row_136952 : ordinaryPi (FullData.A.row (136952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222059) := ⟨Elkies28.K28Q005.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136952 : Fin 149155) 222059
    Elkies28.K28Q005.datum359.translatedRoot Elkies28.K28Q005.datum360.translatedRoot Elkies28.K28Q005.datum361.translatedRoot
    Elkies28.K28Q005.datum359.exponent Elkies28.K28Q005.datum360.exponent Elkies28.K28Q005.datum361.exponent
    Elkies28.K28Q005.datum359.root Elkies28.K28Q005.datum360.root Elkies28.K28Q005.datum361.root
    19776 19777 19778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum359 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum359 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum359 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum360 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum360 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum360 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum361 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum361 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum361 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136952) =
      [(19776, 2), (19777, 2), (19778, 2)])

/-- Fully split scalar CSR row 136953, above 222109. -/
theorem row_136953 : ordinaryPi (FullData.A.row (136953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222109) := ⟨Elkies28.K28Q005.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136953 : Fin 149155) 222109
    Elkies28.K28Q005.datum363.translatedRoot Elkies28.K28Q005.datum364.translatedRoot Elkies28.K28Q005.datum365.translatedRoot
    Elkies28.K28Q005.datum363.exponent Elkies28.K28Q005.datum364.exponent Elkies28.K28Q005.datum365.exponent
    Elkies28.K28Q005.datum363.root Elkies28.K28Q005.datum364.root Elkies28.K28Q005.datum365.root
    19780 19781 19782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum363 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum363 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum363 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum364 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum364 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum364 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum365 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum365 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum365 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136953) =
      [(19780, 2), (19781, 2), (19782, 2)])

/-- Fully split scalar CSR row 136954, above 222149. -/
theorem row_136954 : ordinaryPi (FullData.A.row (136954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222149) := ⟨Elkies28.K28Q005.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136954 : Fin 149155) 222149
    Elkies28.K28Q005.datum368.translatedRoot Elkies28.K28Q005.datum369.translatedRoot Elkies28.K28Q005.datum370.translatedRoot
    Elkies28.K28Q005.datum368.exponent Elkies28.K28Q005.datum369.exponent Elkies28.K28Q005.datum370.exponent
    Elkies28.K28Q005.datum368.root Elkies28.K28Q005.datum369.root Elkies28.K28Q005.datum370.root
    19785 19786 19787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum368 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum368 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum368 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum369 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum369 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum369 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum370 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum370 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum370 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136954) =
      [(19785, 2), (19786, 2), (19787, 2)])

/-- Fully split scalar CSR row 136955, above 222151. -/
theorem row_136955 : ordinaryPi (FullData.A.row (136955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222151) := ⟨Elkies28.K28Q005.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136955 : Fin 149155) 222151
    Elkies28.K28Q005.datum371.translatedRoot Elkies28.K28Q005.datum372.translatedRoot Elkies28.K28Q005.datum373.translatedRoot
    Elkies28.K28Q005.datum371.exponent Elkies28.K28Q005.datum372.exponent Elkies28.K28Q005.datum373.exponent
    Elkies28.K28Q005.datum371.root Elkies28.K28Q005.datum372.root Elkies28.K28Q005.datum373.root
    19788 19789 19790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum371 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum371 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum371 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum372 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum372 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum372 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum373 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum373 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum373 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136955) =
      [(19788, 2), (19789, 2), (19790, 2)])

/-- Fully split scalar CSR row 136956, above 222247. -/
theorem row_136956 : ordinaryPi (FullData.A.row (136956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222247) := ⟨Elkies28.K28Q005.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136956 : Fin 149155) 222247
    Elkies28.K28Q005.datum379.translatedRoot Elkies28.K28Q005.datum380.translatedRoot Elkies28.K28Q005.datum381.translatedRoot
    Elkies28.K28Q005.datum379.exponent Elkies28.K28Q005.datum380.exponent Elkies28.K28Q005.datum381.exponent
    Elkies28.K28Q005.datum379.root Elkies28.K28Q005.datum380.root Elkies28.K28Q005.datum381.root
    19796 19797 19798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum379 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum379 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum379 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum380 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum380 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum380 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum381 ∈ Elkies28.K28C098.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum381 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum381 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136956) =
      [(19796, 2), (19797, 2), (19798, 2)])

/-- Fully split scalar CSR row 136957, above 222289. -/
theorem row_136957 : ordinaryPi (FullData.A.row (136957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222289) := ⟨Elkies28.K28Q005.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136957 : Fin 149155) 222289
    Elkies28.K28Q005.datum383.translatedRoot Elkies28.K28Q005.datum384.translatedRoot Elkies28.K28Q005.datum385.translatedRoot
    Elkies28.K28Q005.datum383.exponent Elkies28.K28Q005.datum384.exponent Elkies28.K28Q005.datum385.exponent
    Elkies28.K28Q005.datum383.root Elkies28.K28Q005.datum384.root Elkies28.K28Q005.datum385.root
    19800 19801 19802
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum383 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum383 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum383 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum384 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum384 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum384 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum385 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum385 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum385 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19802, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136957) =
      [(19800, 2), (19801, 2), (19802, 2)])

/-- Fully split scalar CSR row 136958, above 222311. -/
theorem row_136958 : ordinaryPi (FullData.A.row (136958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222311) := ⟨Elkies28.K28Q005.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136958 : Fin 149155) 222311
    Elkies28.K28Q005.datum386.translatedRoot Elkies28.K28Q005.datum387.translatedRoot Elkies28.K28Q005.datum388.translatedRoot
    Elkies28.K28Q005.datum386.exponent Elkies28.K28Q005.datum387.exponent Elkies28.K28Q005.datum388.exponent
    Elkies28.K28Q005.datum386.root Elkies28.K28Q005.datum387.root Elkies28.K28Q005.datum388.root
    19803 19804 19805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum386 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum386 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum386 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum387 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum387 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum387 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum388 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum388 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum388 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136958) =
      [(19803, 2), (19804, 2), (19805, 2)])

/-- Fully split scalar CSR row 136959, above 222317. -/
theorem row_136959 : ordinaryPi (FullData.A.row (136959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222317) := ⟨Elkies28.K28Q005.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136959 : Fin 149155) 222317
    Elkies28.K28Q005.datum389.translatedRoot Elkies28.K28Q005.datum390.translatedRoot Elkies28.K28Q005.datum391.translatedRoot
    Elkies28.K28Q005.datum389.exponent Elkies28.K28Q005.datum390.exponent Elkies28.K28Q005.datum391.exponent
    Elkies28.K28Q005.datum389.root Elkies28.K28Q005.datum390.root Elkies28.K28Q005.datum391.root
    19806 19807 19808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum389 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum389 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum389 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum390 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum390 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum390 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum391 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum391 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum391 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136959) =
      [(19806, 2), (19807, 2), (19808, 2)])

/-- Fully split scalar CSR row 136960, above 222349. -/
theorem row_136960 : ordinaryPi (FullData.A.row (136960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222349) := ⟨Elkies28.K28Q005.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136960 : Fin 149155) 222349
    Elkies28.K28Q005.datum394.translatedRoot Elkies28.K28Q005.datum395.translatedRoot Elkies28.K28Q005.datum396.translatedRoot
    Elkies28.K28Q005.datum394.exponent Elkies28.K28Q005.datum395.exponent Elkies28.K28Q005.datum396.exponent
    Elkies28.K28Q005.datum394.root Elkies28.K28Q005.datum395.root Elkies28.K28Q005.datum396.root
    19811 19812 19813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum394 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum394 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum394 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum395 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum395 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum395 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum396 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum396 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum396 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136960) =
      [(19811, 2), (19812, 2), (19813, 2)])

/-- Fully split scalar CSR row 136961, above 222493. -/
theorem row_136961 : ordinaryPi (FullData.A.row (136961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222493) := ⟨Elkies28.K28Q006.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136961 : Fin 149155) 222493
    Elkies28.K28Q006.datum004.translatedRoot Elkies28.K28Q006.datum005.translatedRoot Elkies28.K28Q006.datum006.translatedRoot
    Elkies28.K28Q006.datum004.exponent Elkies28.K28Q006.datum005.exponent Elkies28.K28Q006.datum006.exponent
    Elkies28.K28Q006.datum004.root Elkies28.K28Q006.datum005.root Elkies28.K28Q006.datum006.root
    19821 19822 19823
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum004 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum004 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum005 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum005 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum006 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum006 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19823, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136961) =
      [(19821, 2), (19822, 2), (19823, 2)])

/-- Fully split scalar CSR row 136962, above 222499. -/
theorem row_136962 : ordinaryPi (FullData.A.row (136962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222499) := ⟨Elkies28.K28Q006.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136962 : Fin 149155) 222499
    Elkies28.K28Q006.datum007.translatedRoot Elkies28.K28Q006.datum008.translatedRoot Elkies28.K28Q006.datum009.translatedRoot
    Elkies28.K28Q006.datum007.exponent Elkies28.K28Q006.datum008.exponent Elkies28.K28Q006.datum009.exponent
    Elkies28.K28Q006.datum007.root Elkies28.K28Q006.datum008.root Elkies28.K28Q006.datum009.root
    19824 19825 19826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum007 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum007 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum008 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum008 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum009 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum009 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136962) =
      [(19824, 2), (19825, 2), (19826, 2)])

/-- Fully split scalar CSR row 136963, above 222557. -/
theorem row_136963 : ordinaryPi (FullData.A.row (136963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222557) := ⟨Elkies28.K28Q006.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136963 : Fin 149155) 222557
    Elkies28.K28Q006.datum012.translatedRoot Elkies28.K28Q006.datum013.translatedRoot Elkies28.K28Q006.datum014.translatedRoot
    Elkies28.K28Q006.datum012.exponent Elkies28.K28Q006.datum013.exponent Elkies28.K28Q006.datum014.exponent
    Elkies28.K28Q006.datum012.root Elkies28.K28Q006.datum013.root Elkies28.K28Q006.datum014.root
    19829 19830 19831
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum012 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum012 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum013 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum013 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum014 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum014 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19831, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136963) =
      [(19829, 2), (19830, 2), (19831, 2)])

/-- Fully split scalar CSR row 136964, above 222587. -/
theorem row_136964 : ordinaryPi (FullData.A.row (136964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222587) := ⟨Elkies28.K28Q006.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136964 : Fin 149155) 222587
    Elkies28.K28Q006.datum015.translatedRoot Elkies28.K28Q006.datum016.translatedRoot Elkies28.K28Q006.datum017.translatedRoot
    Elkies28.K28Q006.datum015.exponent Elkies28.K28Q006.datum016.exponent Elkies28.K28Q006.datum017.exponent
    Elkies28.K28Q006.datum015.root Elkies28.K28Q006.datum016.root Elkies28.K28Q006.datum017.root
    19832 19833 19834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum015 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum015 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum016 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum016 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum017 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum017 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136964) =
      [(19832, 2), (19833, 2), (19834, 2)])

/-- Fully split scalar CSR row 136965, above 222619. -/
theorem row_136965 : ordinaryPi (FullData.A.row (136965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222619) := ⟨Elkies28.K28Q006.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136965 : Fin 149155) 222619
    Elkies28.K28Q006.datum020.translatedRoot Elkies28.K28Q006.datum021.translatedRoot Elkies28.K28Q006.datum022.translatedRoot
    Elkies28.K28Q006.datum020.exponent Elkies28.K28Q006.datum021.exponent Elkies28.K28Q006.datum022.exponent
    Elkies28.K28Q006.datum020.root Elkies28.K28Q006.datum021.root Elkies28.K28Q006.datum022.root
    19837 19838 19839
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum020 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum020 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum021 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum021 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum022 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum022 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19839, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136965) =
      [(19837, 2), (19838, 2), (19839, 2)])

/-- Fully split scalar CSR row 136966, above 222707. -/
theorem row_136966 : ordinaryPi (FullData.A.row (136966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222707) := ⟨Elkies28.K28Q006.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136966 : Fin 149155) 222707
    Elkies28.K28Q006.datum027.translatedRoot Elkies28.K28Q006.datum028.translatedRoot Elkies28.K28Q006.datum029.translatedRoot
    Elkies28.K28Q006.datum027.exponent Elkies28.K28Q006.datum028.exponent Elkies28.K28Q006.datum029.exponent
    Elkies28.K28Q006.datum027.root Elkies28.K28Q006.datum028.root Elkies28.K28Q006.datum029.root
    19844 19845 19846
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum027 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum027 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum028 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum028 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum029 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum029 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19846, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136966) =
      [(19844, 2), (19845, 2), (19846, 2)])

/-- Fully split scalar CSR row 136967, above 222713. -/
theorem row_136967 : ordinaryPi (FullData.A.row (136967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222713) := ⟨Elkies28.K28Q006.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136967 : Fin 149155) 222713
    Elkies28.K28Q006.datum030.translatedRoot Elkies28.K28Q006.datum031.translatedRoot Elkies28.K28Q006.datum032.translatedRoot
    Elkies28.K28Q006.datum030.exponent Elkies28.K28Q006.datum031.exponent Elkies28.K28Q006.datum032.exponent
    Elkies28.K28Q006.datum030.root Elkies28.K28Q006.datum031.root Elkies28.K28Q006.datum032.root
    19847 19848 19849
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum030 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum030 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum031 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum031 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum032 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum032 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19849, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136967) =
      [(19847, 2), (19848, 2), (19849, 2)])

/-- Fully split scalar CSR row 136968, above 222787. -/
theorem row_136968 : ordinaryPi (FullData.A.row (136968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222787) := ⟨Elkies28.K28Q006.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136968 : Fin 149155) 222787
    Elkies28.K28Q006.datum034.translatedRoot Elkies28.K28Q006.datum035.translatedRoot Elkies28.K28Q006.datum036.translatedRoot
    Elkies28.K28Q006.datum034.exponent Elkies28.K28Q006.datum035.exponent Elkies28.K28Q006.datum036.exponent
    Elkies28.K28Q006.datum034.root Elkies28.K28Q006.datum035.root Elkies28.K28Q006.datum036.root
    19851 19852 19853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum034 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum034 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum035 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum035 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum036 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum036 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136968) =
      [(19851, 2), (19852, 2), (19853, 2)])

/-- Fully split scalar CSR row 136969, above 222823. -/
theorem row_136969 : ordinaryPi (FullData.A.row (136969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222823) := ⟨Elkies28.K28Q006.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136969 : Fin 149155) 222823
    Elkies28.K28Q006.datum039.translatedRoot Elkies28.K28Q006.datum040.translatedRoot Elkies28.K28Q006.datum041.translatedRoot
    Elkies28.K28Q006.datum039.exponent Elkies28.K28Q006.datum040.exponent Elkies28.K28Q006.datum041.exponent
    Elkies28.K28Q006.datum039.root Elkies28.K28Q006.datum040.root Elkies28.K28Q006.datum041.root
    19856 19857 19858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum039 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum039 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum040 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum040 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum041 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum041 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136969) =
      [(19856, 2), (19857, 2), (19858, 2)])

/-- Fully split scalar CSR row 136970, above 222857. -/
theorem row_136970 : ordinaryPi (FullData.A.row (136970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222857) := ⟨Elkies28.K28Q006.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136970 : Fin 149155) 222857
    Elkies28.K28Q006.datum043.translatedRoot Elkies28.K28Q006.datum044.translatedRoot Elkies28.K28Q006.datum045.translatedRoot
    Elkies28.K28Q006.datum043.exponent Elkies28.K28Q006.datum044.exponent Elkies28.K28Q006.datum045.exponent
    Elkies28.K28Q006.datum043.root Elkies28.K28Q006.datum044.root Elkies28.K28Q006.datum045.root
    19860 19861 19862
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum043 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum043 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum044 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum044 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum045 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum045 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19862, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136970) =
      [(19860, 2), (19861, 2), (19862, 2)])

/-- Fully split scalar CSR row 136971, above 222913. -/
theorem row_136971 : ordinaryPi (FullData.A.row (136971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222913) := ⟨Elkies28.K28Q006.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136971 : Fin 149155) 222913
    Elkies28.K28Q006.datum048.translatedRoot Elkies28.K28Q006.datum049.translatedRoot Elkies28.K28Q006.datum050.translatedRoot
    Elkies28.K28Q006.datum048.exponent Elkies28.K28Q006.datum049.exponent Elkies28.K28Q006.datum050.exponent
    Elkies28.K28Q006.datum048.root Elkies28.K28Q006.datum049.root Elkies28.K28Q006.datum050.root
    19865 19866 19867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum048 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum048 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum049 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum049 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum050 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum050 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136971) =
      [(19865, 2), (19866, 2), (19867, 2)])

/-- Fully split scalar CSR row 136972, above 222967. -/
theorem row_136972 : ordinaryPi (FullData.A.row (136972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222967) := ⟨Elkies28.K28Q006.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136972 : Fin 149155) 222967
    Elkies28.K28Q006.datum055.translatedRoot Elkies28.K28Q006.datum056.translatedRoot Elkies28.K28Q006.datum057.translatedRoot
    Elkies28.K28Q006.datum055.exponent Elkies28.K28Q006.datum056.exponent Elkies28.K28Q006.datum057.exponent
    Elkies28.K28Q006.datum055.root Elkies28.K28Q006.datum056.root Elkies28.K28Q006.datum057.root
    19872 19873 19874
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum055 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum055 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum056 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum056 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum057 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum057 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum057 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19874, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136972) =
      [(19872, 2), (19873, 2), (19874, 2)])

/-- Fully split scalar CSR row 136973, above 222977. -/
theorem row_136973 : ordinaryPi (FullData.A.row (136973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 222977) := ⟨Elkies28.K28Q006.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136973 : Fin 149155) 222977
    Elkies28.K28Q006.datum058.translatedRoot Elkies28.K28Q006.datum059.translatedRoot Elkies28.K28Q006.datum060.translatedRoot
    Elkies28.K28Q006.datum058.exponent Elkies28.K28Q006.datum059.exponent Elkies28.K28Q006.datum060.exponent
    Elkies28.K28Q006.datum058.root Elkies28.K28Q006.datum059.root Elkies28.K28Q006.datum060.root
    19875 19876 19877
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum058 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum058 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum059 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum059 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum059 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum060 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum060 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19877, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136973) =
      [(19875, 2), (19876, 2), (19877, 2)])

/-- Fully split scalar CSR row 136974, above 223007. -/
theorem row_136974 : ordinaryPi (FullData.A.row (136974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 223007) := ⟨Elkies28.K28Q006.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136974 : Fin 149155) 223007
    Elkies28.K28Q006.datum063.translatedRoot Elkies28.K28Q006.datum064.translatedRoot Elkies28.K28Q006.datum065.translatedRoot
    Elkies28.K28Q006.datum063.exponent Elkies28.K28Q006.datum064.exponent Elkies28.K28Q006.datum065.exponent
    Elkies28.K28Q006.datum063.root Elkies28.K28Q006.datum064.root Elkies28.K28Q006.datum065.root
    19880 19881 19882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum063 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum063 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum063 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum064 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum064 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum065 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum065 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136974) =
      [(19880, 2), (19881, 2), (19882, 2)])

/-- Fully split scalar CSR row 136975, above 223037. -/
theorem row_136975 : ordinaryPi (FullData.A.row (136975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 223037) := ⟨Elkies28.K28Q006.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136975 : Fin 149155) 223037
    Elkies28.K28Q006.datum067.translatedRoot Elkies28.K28Q006.datum068.translatedRoot Elkies28.K28Q006.datum069.translatedRoot
    Elkies28.K28Q006.datum067.exponent Elkies28.K28Q006.datum068.exponent Elkies28.K28Q006.datum069.exponent
    Elkies28.K28Q006.datum067.root Elkies28.K28Q006.datum068.root Elkies28.K28Q006.datum069.root
    19884 19885 19886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum067 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum067 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum068 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum068 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum069 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum069 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136975) =
      [(19884, 2), (19885, 2), (19886, 2)])

/-- Fully split scalar CSR row 136976, above 223439. -/
theorem row_136976 : ordinaryPi (FullData.A.row (136976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 223439) := ⟨Elkies28.K28Q006.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136976 : Fin 149155) 223439
    Elkies28.K28Q006.datum090.translatedRoot Elkies28.K28Q006.datum091.translatedRoot Elkies28.K28Q006.datum092.translatedRoot
    Elkies28.K28Q006.datum090.exponent Elkies28.K28Q006.datum091.exponent Elkies28.K28Q006.datum092.exponent
    Elkies28.K28Q006.datum090.root Elkies28.K28Q006.datum091.root Elkies28.K28Q006.datum092.root
    19907 19908 19909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum090 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum090 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum091 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum091 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum092 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum092 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136976) =
      [(19907, 2), (19908, 2), (19909, 2)])

/-- Fully split scalar CSR row 136977, above 223463. -/
theorem row_136977 : ordinaryPi (FullData.A.row (136977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 223463) := ⟨Elkies28.K28Q006.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136977 : Fin 149155) 223463
    Elkies28.K28Q006.datum094.translatedRoot Elkies28.K28Q006.datum095.translatedRoot Elkies28.K28Q006.datum096.translatedRoot
    Elkies28.K28Q006.datum094.exponent Elkies28.K28Q006.datum095.exponent Elkies28.K28Q006.datum096.exponent
    Elkies28.K28Q006.datum094.root Elkies28.K28Q006.datum095.root Elkies28.K28Q006.datum096.root
    19911 19912 19913
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum094 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum094 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum095 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum095 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum096 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum096 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19913, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136977) =
      [(19911, 2), (19912, 2), (19913, 2)])

/-- Fully split scalar CSR row 136978, above 223543. -/
theorem row_136978 : ordinaryPi (FullData.A.row (136978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 223543) := ⟨Elkies28.K28Q006.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136978 : Fin 149155) 223543
    Elkies28.K28Q006.datum098.translatedRoot Elkies28.K28Q006.datum099.translatedRoot Elkies28.K28Q006.datum100.translatedRoot
    Elkies28.K28Q006.datum098.exponent Elkies28.K28Q006.datum099.exponent Elkies28.K28Q006.datum100.exponent
    Elkies28.K28Q006.datum098.root Elkies28.K28Q006.datum099.root Elkies28.K28Q006.datum100.root
    19915 19916 19917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum098 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum098 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum099 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum099 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum100 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum100 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136978) =
      [(19915, 2), (19916, 2), (19917, 2)])

/-- Fully split scalar CSR row 136979, above 223633. -/
theorem row_136979 : ordinaryPi (FullData.A.row (136979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 223633) := ⟨Elkies28.K28Q006.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136979 : Fin 149155) 223633
    Elkies28.K28Q006.datum103.translatedRoot Elkies28.K28Q006.datum104.translatedRoot Elkies28.K28Q006.datum105.translatedRoot
    Elkies28.K28Q006.datum103.exponent Elkies28.K28Q006.datum104.exponent Elkies28.K28Q006.datum105.exponent
    Elkies28.K28Q006.datum103.root Elkies28.K28Q006.datum104.root Elkies28.K28Q006.datum105.root
    19920 19921 19922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum103 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum103 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum104 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum104 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum105 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum105 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136979) =
      [(19920, 2), (19921, 2), (19922, 2)])

/-- Fully split scalar CSR row 136980, above 223637. -/
theorem row_136980 : ordinaryPi (FullData.A.row (136980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 223637) := ⟨Elkies28.K28Q006.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136980 : Fin 149155) 223637
    Elkies28.K28Q006.datum106.translatedRoot Elkies28.K28Q006.datum107.translatedRoot Elkies28.K28Q006.datum108.translatedRoot
    Elkies28.K28Q006.datum106.exponent Elkies28.K28Q006.datum107.exponent Elkies28.K28Q006.datum108.exponent
    Elkies28.K28Q006.datum106.root Elkies28.K28Q006.datum107.root Elkies28.K28Q006.datum108.root
    19923 19924 19925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum106 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum106 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum107 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum107 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum108 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum108 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136980) =
      [(19923, 2), (19924, 2), (19925, 2)])

/-- Fully split scalar CSR row 136981, above 223667. -/
theorem row_136981 : ordinaryPi (FullData.A.row (136981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 223667) := ⟨Elkies28.K28Q006.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136981 : Fin 149155) 223667
    Elkies28.K28Q006.datum109.translatedRoot Elkies28.K28Q006.datum110.translatedRoot Elkies28.K28Q006.datum111.translatedRoot
    Elkies28.K28Q006.datum109.exponent Elkies28.K28Q006.datum110.exponent Elkies28.K28Q006.datum111.exponent
    Elkies28.K28Q006.datum109.root Elkies28.K28Q006.datum110.root Elkies28.K28Q006.datum111.root
    19926 19927 19928
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum109 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum109 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum110 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum110 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum111 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum111 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19928, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136981) =
      [(19926, 2), (19927, 2), (19928, 2)])

/-- Fully split scalar CSR row 136982, above 223759. -/
theorem row_136982 : ordinaryPi (FullData.A.row (136982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 223759) := ⟨Elkies28.K28Q006.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136982 : Fin 149155) 223759
    Elkies28.K28Q006.datum116.translatedRoot Elkies28.K28Q006.datum117.translatedRoot Elkies28.K28Q006.datum118.translatedRoot
    Elkies28.K28Q006.datum116.exponent Elkies28.K28Q006.datum117.exponent Elkies28.K28Q006.datum118.exponent
    Elkies28.K28Q006.datum116.root Elkies28.K28Q006.datum117.root Elkies28.K28Q006.datum118.root
    19933 19934 19935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum116 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum116 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum117 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum117 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum118 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum118 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136982) =
      [(19933, 2), (19934, 2), (19935, 2)])

/-- Fully split scalar CSR row 136983, above 223963. -/
theorem row_136983 : ordinaryPi (FullData.A.row (136983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 223963) := ⟨Elkies28.K28Q006.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136983 : Fin 149155) 223963
    Elkies28.K28Q006.datum126.translatedRoot Elkies28.K28Q006.datum127.translatedRoot Elkies28.K28Q006.datum128.translatedRoot
    Elkies28.K28Q006.datum126.exponent Elkies28.K28Q006.datum127.exponent Elkies28.K28Q006.datum128.exponent
    Elkies28.K28Q006.datum126.root Elkies28.K28Q006.datum127.root Elkies28.K28Q006.datum128.root
    19943 19944 19945
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum126 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum126 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum127 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum127 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum127 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum128 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum128 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum128 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19945, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136983) =
      [(19943, 2), (19944, 2), (19945, 2)])

/-- Fully split scalar CSR row 136984, above 223969. -/
theorem row_136984 : ordinaryPi (FullData.A.row (136984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 223969) := ⟨Elkies28.K28Q006.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136984 : Fin 149155) 223969
    Elkies28.K28Q006.datum129.translatedRoot Elkies28.K28Q006.datum130.translatedRoot Elkies28.K28Q006.datum131.translatedRoot
    Elkies28.K28Q006.datum129.exponent Elkies28.K28Q006.datum130.exponent Elkies28.K28Q006.datum131.exponent
    Elkies28.K28Q006.datum129.root Elkies28.K28Q006.datum130.root Elkies28.K28Q006.datum131.root
    19946 19947 19948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum129 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum129 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum130 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum130 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum131 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum131 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136984) =
      [(19946, 2), (19947, 2), (19948, 2)])

/-- Fully split scalar CSR row 136985, above 224177. -/
theorem row_136985 : ordinaryPi (FullData.A.row (136985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224177) := ⟨Elkies28.K28Q006.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136985 : Fin 149155) 224177
    Elkies28.K28Q006.datum141.translatedRoot Elkies28.K28Q006.datum142.translatedRoot Elkies28.K28Q006.datum143.translatedRoot
    Elkies28.K28Q006.datum141.exponent Elkies28.K28Q006.datum142.exponent Elkies28.K28Q006.datum143.exponent
    Elkies28.K28Q006.datum141.root Elkies28.K28Q006.datum142.root Elkies28.K28Q006.datum143.root
    19958 19959 19960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum141 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum141 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum142 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum142 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum143 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum143 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136985) =
      [(19958, 2), (19959, 2), (19960, 2)])

/-- Fully split scalar CSR row 136986, above 224233. -/
theorem row_136986 : ordinaryPi (FullData.A.row (136986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224233) := ⟨Elkies28.K28Q006.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136986 : Fin 149155) 224233
    Elkies28.K28Q006.datum146.translatedRoot Elkies28.K28Q006.datum147.translatedRoot Elkies28.K28Q006.datum148.translatedRoot
    Elkies28.K28Q006.datum146.exponent Elkies28.K28Q006.datum147.exponent Elkies28.K28Q006.datum148.exponent
    Elkies28.K28Q006.datum146.root Elkies28.K28Q006.datum147.root Elkies28.K28Q006.datum148.root
    19963 19964 19965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum146 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum146 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum146 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum147 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum147 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum148 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum148 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum148 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136986) =
      [(19963, 2), (19964, 2), (19965, 2)])

/-- Fully split scalar CSR row 136987, above 224239. -/
theorem row_136987 : ordinaryPi (FullData.A.row (136987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224239) := ⟨Elkies28.K28Q006.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136987 : Fin 149155) 224239
    Elkies28.K28Q006.datum149.translatedRoot Elkies28.K28Q006.datum150.translatedRoot Elkies28.K28Q006.datum151.translatedRoot
    Elkies28.K28Q006.datum149.exponent Elkies28.K28Q006.datum150.exponent Elkies28.K28Q006.datum151.exponent
    Elkies28.K28Q006.datum149.root Elkies28.K28Q006.datum150.root Elkies28.K28Q006.datum151.root
    19966 19967 19968
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum149 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum149 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum150 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum150 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum151 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum151 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19968, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136987) =
      [(19966, 2), (19967, 2), (19968, 2)])

/-- Fully split scalar CSR row 136988, above 224251. -/
theorem row_136988 : ordinaryPi (FullData.A.row (136988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224251) := ⟨Elkies28.K28Q006.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136988 : Fin 149155) 224251
    Elkies28.K28Q006.datum152.translatedRoot Elkies28.K28Q006.datum153.translatedRoot Elkies28.K28Q006.datum154.translatedRoot
    Elkies28.K28Q006.datum152.exponent Elkies28.K28Q006.datum153.exponent Elkies28.K28Q006.datum154.exponent
    Elkies28.K28Q006.datum152.root Elkies28.K28Q006.datum153.root Elkies28.K28Q006.datum154.root
    19969 19970 19971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum152 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum152 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum153 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum153 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum154 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum154 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136988) =
      [(19969, 2), (19970, 2), (19971, 2)])

/-- Fully split scalar CSR row 136989, above 224261. -/
theorem row_136989 : ordinaryPi (FullData.A.row (136989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224261) := ⟨Elkies28.K28Q006.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136989 : Fin 149155) 224261
    Elkies28.K28Q006.datum155.translatedRoot Elkies28.K28Q006.datum156.translatedRoot Elkies28.K28Q006.datum157.translatedRoot
    Elkies28.K28Q006.datum155.exponent Elkies28.K28Q006.datum156.exponent Elkies28.K28Q006.datum157.exponent
    Elkies28.K28Q006.datum155.root Elkies28.K28Q006.datum156.root Elkies28.K28Q006.datum157.root
    19972 19973 19974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum155 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum155 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum156 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum156 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum157 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum157 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136989) =
      [(19972, 2), (19973, 2), (19974, 2)])

/-- Fully split scalar CSR row 136990, above 224303. -/
theorem row_136990 : ordinaryPi (FullData.A.row (136990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224303) := ⟨Elkies28.K28Q006.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136990 : Fin 149155) 224303
    Elkies28.K28Q006.datum161.translatedRoot Elkies28.K28Q006.datum162.translatedRoot Elkies28.K28Q006.datum163.translatedRoot
    Elkies28.K28Q006.datum161.exponent Elkies28.K28Q006.datum162.exponent Elkies28.K28Q006.datum163.exponent
    Elkies28.K28Q006.datum161.root Elkies28.K28Q006.datum162.root Elkies28.K28Q006.datum163.root
    19978 19979 19980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum161 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum161 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum162 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum162 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum163 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum163 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136990) =
      [(19978, 2), (19979, 2), (19980, 2)])

/-- Fully split scalar CSR row 136991, above 224429. -/
theorem row_136991 : ordinaryPi (FullData.A.row (136991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224429) := ⟨Elkies28.K28Q006.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136991 : Fin 149155) 224429
    Elkies28.K28Q006.datum170.translatedRoot Elkies28.K28Q006.datum171.translatedRoot Elkies28.K28Q006.datum172.translatedRoot
    Elkies28.K28Q006.datum170.exponent Elkies28.K28Q006.datum171.exponent Elkies28.K28Q006.datum172.exponent
    Elkies28.K28Q006.datum170.root Elkies28.K28Q006.datum171.root Elkies28.K28Q006.datum172.root
    19987 19988 19989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum170 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum170 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum171 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum171 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum172 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum172 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136991) =
      [(19987, 2), (19988, 2), (19989, 2)])

/-- Fully split scalar CSR row 136992, above 224467. -/
theorem row_136992 : ordinaryPi (FullData.A.row (136992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224467) := ⟨Elkies28.K28Q006.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136992 : Fin 149155) 224467
    Elkies28.K28Q006.datum173.translatedRoot Elkies28.K28Q006.datum174.translatedRoot Elkies28.K28Q006.datum175.translatedRoot
    Elkies28.K28Q006.datum173.exponent Elkies28.K28Q006.datum174.exponent Elkies28.K28Q006.datum175.exponent
    Elkies28.K28Q006.datum173.root Elkies28.K28Q006.datum174.root Elkies28.K28Q006.datum175.root
    19990 19991 19992
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum173 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum173 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum174 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum174 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum174 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum175 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum175 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19992, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136992) =
      [(19990, 2), (19991, 2), (19992, 2)])

/-- Fully split scalar CSR row 136993, above 224473. -/
theorem row_136993 : ordinaryPi (FullData.A.row (136993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224473) := ⟨Elkies28.K28Q006.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136993 : Fin 149155) 224473
    Elkies28.K28Q006.datum176.translatedRoot Elkies28.K28Q006.datum177.translatedRoot Elkies28.K28Q006.datum178.translatedRoot
    Elkies28.K28Q006.datum176.exponent Elkies28.K28Q006.datum177.exponent Elkies28.K28Q006.datum178.exponent
    Elkies28.K28Q006.datum176.root Elkies28.K28Q006.datum177.root Elkies28.K28Q006.datum178.root
    19993 19994 19995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum176 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum176 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum176 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum177 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum177 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum177 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum178 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum178 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum178 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136993) =
      [(19993, 2), (19994, 2), (19995, 2)])

/-- Fully split scalar CSR row 136994, above 224527. -/
theorem row_136994 : ordinaryPi (FullData.A.row (136994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224527) := ⟨Elkies28.K28Q006.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136994 : Fin 149155) 224527
    Elkies28.K28Q006.datum181.translatedRoot Elkies28.K28Q006.datum182.translatedRoot Elkies28.K28Q006.datum183.translatedRoot
    Elkies28.K28Q006.datum181.exponent Elkies28.K28Q006.datum182.exponent Elkies28.K28Q006.datum183.exponent
    Elkies28.K28Q006.datum181.root Elkies28.K28Q006.datum182.root Elkies28.K28Q006.datum183.root
    19998 19999 20000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum181 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum181 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum182 ∈ Elkies28.K28C099.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum182 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨19999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum183 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum183 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136994) =
      [(19998, 2), (19999, 2), (20000, 2)])

/-- Fully split scalar CSR row 136995, above 224737. -/
theorem row_136995 : ordinaryPi (FullData.A.row (136995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224737) := ⟨Elkies28.K28Q006.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136995 : Fin 149155) 224737
    Elkies28.K28Q006.datum193.translatedRoot Elkies28.K28Q006.datum194.translatedRoot Elkies28.K28Q006.datum195.translatedRoot
    Elkies28.K28Q006.datum193.exponent Elkies28.K28Q006.datum194.exponent Elkies28.K28Q006.datum195.exponent
    Elkies28.K28Q006.datum193.root Elkies28.K28Q006.datum194.root Elkies28.K28Q006.datum195.root
    20010 20011 20012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum193 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum193 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum194 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum194 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum195 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum195 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum195 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136995) =
      [(20010, 2), (20011, 2), (20012, 2)])

/-- Fully split scalar CSR row 136996, above 224897. -/
theorem row_136996 : ordinaryPi (FullData.A.row (136996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224897) := ⟨Elkies28.K28Q006.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136996 : Fin 149155) 224897
    Elkies28.K28Q006.datum204.translatedRoot Elkies28.K28Q006.datum205.translatedRoot Elkies28.K28Q006.datum206.translatedRoot
    Elkies28.K28Q006.datum204.exponent Elkies28.K28Q006.datum205.exponent Elkies28.K28Q006.datum206.exponent
    Elkies28.K28Q006.datum204.root Elkies28.K28Q006.datum205.root Elkies28.K28Q006.datum206.root
    20021 20022 20023
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum204 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum204 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum204 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum205 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum205 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum205 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum206 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum206 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum206 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20023, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136996) =
      [(20021, 2), (20022, 2), (20023, 2)])

/-- Fully split scalar CSR row 136997, above 224911. -/
theorem row_136997 : ordinaryPi (FullData.A.row (136997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224911) := ⟨Elkies28.K28Q006.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136997 : Fin 149155) 224911
    Elkies28.K28Q006.datum207.translatedRoot Elkies28.K28Q006.datum208.translatedRoot Elkies28.K28Q006.datum209.translatedRoot
    Elkies28.K28Q006.datum207.exponent Elkies28.K28Q006.datum208.exponent Elkies28.K28Q006.datum209.exponent
    Elkies28.K28Q006.datum207.root Elkies28.K28Q006.datum208.root Elkies28.K28Q006.datum209.root
    20024 20025 20026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum207 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum207 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum207 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum208 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum208 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum208 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum209 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum209 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum209 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136997) =
      [(20024, 2), (20025, 2), (20026, 2)])

/-- Fully split scalar CSR row 136998, above 224929. -/
theorem row_136998 : ordinaryPi (FullData.A.row (136998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 224929) := ⟨Elkies28.K28Q006.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136998 : Fin 149155) 224929
    Elkies28.K28Q006.datum210.translatedRoot Elkies28.K28Q006.datum211.translatedRoot Elkies28.K28Q006.datum212.translatedRoot
    Elkies28.K28Q006.datum210.exponent Elkies28.K28Q006.datum211.exponent Elkies28.K28Q006.datum212.exponent
    Elkies28.K28Q006.datum210.root Elkies28.K28Q006.datum211.root Elkies28.K28Q006.datum212.root
    20027 20028 20029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum210 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum210 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum210 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum211 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum211 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum211 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum212 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum212 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum212 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136998) =
      [(20027, 2), (20028, 2), (20029, 2)])

/-- Fully split scalar CSR row 136999, above 225109. -/
theorem row_136999 : ordinaryPi (FullData.A.row (136999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225109) := ⟨Elkies28.K28Q006.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136999 : Fin 149155) 225109
    Elkies28.K28Q006.datum221.translatedRoot Elkies28.K28Q006.datum222.translatedRoot Elkies28.K28Q006.datum223.translatedRoot
    Elkies28.K28Q006.datum221.exponent Elkies28.K28Q006.datum222.exponent Elkies28.K28Q006.datum223.exponent
    Elkies28.K28Q006.datum221.root Elkies28.K28Q006.datum222.root Elkies28.K28Q006.datum223.root
    20038 20039 20040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum221 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum221 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum221 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum222 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum222 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum222 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum223 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum223 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum223 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136999) =
      [(20038, 2), (20039, 2), (20040, 2)])

/-- Fully split scalar CSR row 137000, above 225227. -/
theorem row_137000 : ordinaryPi (FullData.A.row (137000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225227) := ⟨Elkies28.K28Q006.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137000 : Fin 149155) 225227
    Elkies28.K28Q006.datum231.translatedRoot Elkies28.K28Q006.datum232.translatedRoot Elkies28.K28Q006.datum233.translatedRoot
    Elkies28.K28Q006.datum231.exponent Elkies28.K28Q006.datum232.exponent Elkies28.K28Q006.datum233.exponent
    Elkies28.K28Q006.datum231.root Elkies28.K28Q006.datum232.root Elkies28.K28Q006.datum233.root
    20048 20049 20050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum231 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum231 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum231 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum232 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum232 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum232 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum233 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum233 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum233 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137000) =
      [(20048, 2), (20049, 2), (20050, 2)])

/-- Fully split scalar CSR row 137001, above 225263. -/
theorem row_137001 : ordinaryPi (FullData.A.row (137001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225263) := ⟨Elkies28.K28Q006.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137001 : Fin 149155) 225263
    Elkies28.K28Q006.datum235.translatedRoot Elkies28.K28Q006.datum236.translatedRoot Elkies28.K28Q006.datum237.translatedRoot
    Elkies28.K28Q006.datum235.exponent Elkies28.K28Q006.datum236.exponent Elkies28.K28Q006.datum237.exponent
    Elkies28.K28Q006.datum235.root Elkies28.K28Q006.datum236.root Elkies28.K28Q006.datum237.root
    20052 20053 20054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum235 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum235 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum235 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum236 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum236 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum237 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum237 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137001) =
      [(20052, 2), (20053, 2), (20054, 2)])

/-- Fully split scalar CSR row 137002, above 225347. -/
theorem row_137002 : ordinaryPi (FullData.A.row (137002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225347) := ⟨Elkies28.K28Q006.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137002 : Fin 149155) 225347
    Elkies28.K28Q006.datum243.translatedRoot Elkies28.K28Q006.datum244.translatedRoot Elkies28.K28Q006.datum245.translatedRoot
    Elkies28.K28Q006.datum243.exponent Elkies28.K28Q006.datum244.exponent Elkies28.K28Q006.datum245.exponent
    Elkies28.K28Q006.datum243.root Elkies28.K28Q006.datum244.root Elkies28.K28Q006.datum245.root
    20060 20061 20062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum243 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum243 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum243 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum244 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum244 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum244 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum245 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum245 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum245 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137002) =
      [(20060, 2), (20061, 2), (20062, 2)])

/-- Fully split scalar CSR row 137003, above 225353. -/
theorem row_137003 : ordinaryPi (FullData.A.row (137003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225353) := ⟨Elkies28.K28Q006.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137003 : Fin 149155) 225353
    Elkies28.K28Q006.datum247.translatedRoot Elkies28.K28Q006.datum248.translatedRoot Elkies28.K28Q006.datum249.translatedRoot
    Elkies28.K28Q006.datum247.exponent Elkies28.K28Q006.datum248.exponent Elkies28.K28Q006.datum249.exponent
    Elkies28.K28Q006.datum247.root Elkies28.K28Q006.datum248.root Elkies28.K28Q006.datum249.root
    20064 20065 20066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum247 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum247 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum247 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum248 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum248 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum248 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum249 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum249 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum249 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137003) =
      [(20064, 2), (20065, 2), (20066, 2)])

/-- Fully split scalar CSR row 137004, above 225371. -/
theorem row_137004 : ordinaryPi (FullData.A.row (137004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225371) := ⟨Elkies28.K28Q006.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137004 : Fin 149155) 225371
    Elkies28.K28Q006.datum250.translatedRoot Elkies28.K28Q006.datum251.translatedRoot Elkies28.K28Q006.datum252.translatedRoot
    Elkies28.K28Q006.datum250.exponent Elkies28.K28Q006.datum251.exponent Elkies28.K28Q006.datum252.exponent
    Elkies28.K28Q006.datum250.root Elkies28.K28Q006.datum251.root Elkies28.K28Q006.datum252.root
    20067 20068 20069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum250 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum250 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum250 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum251 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum251 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum252 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum252 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137004) =
      [(20067, 2), (20068, 2), (20069, 2)])

/-- Fully split scalar CSR row 137005, above 225373. -/
theorem row_137005 : ordinaryPi (FullData.A.row (137005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225373) := ⟨Elkies28.K28Q006.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137005 : Fin 149155) 225373
    Elkies28.K28Q006.datum253.translatedRoot Elkies28.K28Q006.datum254.translatedRoot Elkies28.K28Q006.datum255.translatedRoot
    Elkies28.K28Q006.datum253.exponent Elkies28.K28Q006.datum254.exponent Elkies28.K28Q006.datum255.exponent
    Elkies28.K28Q006.datum253.root Elkies28.K28Q006.datum254.root Elkies28.K28Q006.datum255.root
    20070 20071 20072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum253 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum253 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum253 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum254 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum254 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum254 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum255 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum255 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum255 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137005) =
      [(20070, 2), (20071, 2), (20072, 2)])

/-- Fully split scalar CSR row 137006, above 225493. -/
theorem row_137006 : ordinaryPi (FullData.A.row (137006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225493) := ⟨Elkies28.K28Q006.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137006 : Fin 149155) 225493
    Elkies28.K28Q006.datum259.translatedRoot Elkies28.K28Q006.datum260.translatedRoot Elkies28.K28Q006.datum261.translatedRoot
    Elkies28.K28Q006.datum259.exponent Elkies28.K28Q006.datum260.exponent Elkies28.K28Q006.datum261.exponent
    Elkies28.K28Q006.datum259.root Elkies28.K28Q006.datum260.root Elkies28.K28Q006.datum261.root
    20076 20077 20078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum259 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum259 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum259 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum260 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum260 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum260 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum261 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum261 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum261 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137006) =
      [(20076, 2), (20077, 2), (20078, 2)])

/-- Fully split scalar CSR row 137007, above 225499. -/
theorem row_137007 : ordinaryPi (FullData.A.row (137007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225499) := ⟨Elkies28.K28Q006.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137007 : Fin 149155) 225499
    Elkies28.K28Q006.datum262.translatedRoot Elkies28.K28Q006.datum263.translatedRoot Elkies28.K28Q006.datum264.translatedRoot
    Elkies28.K28Q006.datum262.exponent Elkies28.K28Q006.datum263.exponent Elkies28.K28Q006.datum264.exponent
    Elkies28.K28Q006.datum262.root Elkies28.K28Q006.datum263.root Elkies28.K28Q006.datum264.root
    20079 20080 20081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum262 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum262 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum262 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum263 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum263 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum264 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum264 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137007) =
      [(20079, 2), (20080, 2), (20081, 2)])

/-- Fully split scalar CSR row 137008, above 225529. -/
theorem row_137008 : ordinaryPi (FullData.A.row (137008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225529) := ⟨Elkies28.K28Q006.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137008 : Fin 149155) 225529
    Elkies28.K28Q006.datum268.translatedRoot Elkies28.K28Q006.datum269.translatedRoot Elkies28.K28Q006.datum270.translatedRoot
    Elkies28.K28Q006.datum268.exponent Elkies28.K28Q006.datum269.exponent Elkies28.K28Q006.datum270.exponent
    Elkies28.K28Q006.datum268.root Elkies28.K28Q006.datum269.root Elkies28.K28Q006.datum270.root
    20085 20086 20087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum268 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum268 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum268 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum269 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum269 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum269 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum270 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum270 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum270 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137008) =
      [(20085, 2), (20086, 2), (20087, 2)])

/-- Fully split scalar CSR row 137009, above 225637. -/
theorem row_137009 : ordinaryPi (FullData.A.row (137009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225637) := ⟨Elkies28.K28Q006.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137009 : Fin 149155) 225637
    Elkies28.K28Q006.datum275.translatedRoot Elkies28.K28Q006.datum276.translatedRoot Elkies28.K28Q006.datum277.translatedRoot
    Elkies28.K28Q006.datum275.exponent Elkies28.K28Q006.datum276.exponent Elkies28.K28Q006.datum277.exponent
    Elkies28.K28Q006.datum275.root Elkies28.K28Q006.datum276.root Elkies28.K28Q006.datum277.root
    20092 20093 20094
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum275 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum275 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum275 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum276 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum276 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum277 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum277 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum277 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20094, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137009) =
      [(20092, 2), (20093, 2), (20094, 2)])

/-- Fully split scalar CSR row 137010, above 225671. -/
theorem row_137010 : ordinaryPi (FullData.A.row (137010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225671) := ⟨Elkies28.K28Q006.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137010 : Fin 149155) 225671
    Elkies28.K28Q006.datum278.translatedRoot Elkies28.K28Q006.datum279.translatedRoot Elkies28.K28Q006.datum280.translatedRoot
    Elkies28.K28Q006.datum278.exponent Elkies28.K28Q006.datum279.exponent Elkies28.K28Q006.datum280.exponent
    Elkies28.K28Q006.datum278.root Elkies28.K28Q006.datum279.root Elkies28.K28Q006.datum280.root
    20095 20096 20097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum278 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum278 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum278 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum279 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum279 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum279 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum280 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum280 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum280 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137010) =
      [(20095, 2), (20096, 2), (20097, 2)])

/-- Fully split scalar CSR row 137011, above 225749. -/
theorem row_137011 : ordinaryPi (FullData.A.row (137011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225749) := ⟨Elkies28.K28Q006.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137011 : Fin 149155) 225749
    Elkies28.K28Q006.datum282.translatedRoot Elkies28.K28Q006.datum283.translatedRoot Elkies28.K28Q006.datum284.translatedRoot
    Elkies28.K28Q006.datum282.exponent Elkies28.K28Q006.datum283.exponent Elkies28.K28Q006.datum284.exponent
    Elkies28.K28Q006.datum282.root Elkies28.K28Q006.datum283.root Elkies28.K28Q006.datum284.root
    20099 20100 20101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum282 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum282 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum282 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum283 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum283 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum283 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum284 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum284 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum284 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137011) =
      [(20099, 2), (20100, 2), (20101, 2)])

/-- Fully split scalar CSR row 137012, above 225859. -/
theorem row_137012 : ordinaryPi (FullData.A.row (137012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225859) := ⟨Elkies28.K28Q006.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137012 : Fin 149155) 225859
    Elkies28.K28Q006.datum290.translatedRoot Elkies28.K28Q006.datum291.translatedRoot Elkies28.K28Q006.datum292.translatedRoot
    Elkies28.K28Q006.datum290.exponent Elkies28.K28Q006.datum291.exponent Elkies28.K28Q006.datum292.exponent
    Elkies28.K28Q006.datum290.root Elkies28.K28Q006.datum291.root Elkies28.K28Q006.datum292.root
    20107 20108 20109
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum290 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum290 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum291 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum291 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum291 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum292 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum292 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum292 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20109, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137012) =
      [(20107, 2), (20108, 2), (20109, 2)])

/-- Fully split scalar CSR row 137013, above 225871. -/
theorem row_137013 : ordinaryPi (FullData.A.row (137013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225871) := ⟨Elkies28.K28Q006.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137013 : Fin 149155) 225871
    Elkies28.K28Q006.datum293.translatedRoot Elkies28.K28Q006.datum294.translatedRoot Elkies28.K28Q006.datum295.translatedRoot
    Elkies28.K28Q006.datum293.exponent Elkies28.K28Q006.datum294.exponent Elkies28.K28Q006.datum295.exponent
    Elkies28.K28Q006.datum293.root Elkies28.K28Q006.datum294.root Elkies28.K28Q006.datum295.root
    20110 20111 20112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum293 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum293 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum293 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum294 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum294 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum294 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum295 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum295 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum295 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137013) =
      [(20110, 2), (20111, 2), (20112, 2)])

/-- Fully split scalar CSR row 137014, above 225889. -/
theorem row_137014 : ordinaryPi (FullData.A.row (137014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225889) := ⟨Elkies28.K28Q006.datum296.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137014 : Fin 149155) 225889
    Elkies28.K28Q006.datum296.translatedRoot Elkies28.K28Q006.datum297.translatedRoot Elkies28.K28Q006.datum298.translatedRoot
    Elkies28.K28Q006.datum296.exponent Elkies28.K28Q006.datum297.exponent Elkies28.K28Q006.datum298.exponent
    Elkies28.K28Q006.datum296.root Elkies28.K28Q006.datum297.root Elkies28.K28Q006.datum298.root
    20113 20114 20115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum296 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum296 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum296 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum297 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum297 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum297 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum298 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum298 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137014) =
      [(20113, 2), (20114, 2), (20115, 2)])

/-- Fully split scalar CSR row 137015, above 225931. -/
theorem row_137015 : ordinaryPi (FullData.A.row (137015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 225931) := ⟨Elkies28.K28Q006.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137015 : Fin 149155) 225931
    Elkies28.K28Q006.datum300.translatedRoot Elkies28.K28Q006.datum301.translatedRoot Elkies28.K28Q006.datum302.translatedRoot
    Elkies28.K28Q006.datum300.exponent Elkies28.K28Q006.datum301.exponent Elkies28.K28Q006.datum302.exponent
    Elkies28.K28Q006.datum300.root Elkies28.K28Q006.datum301.root Elkies28.K28Q006.datum302.root
    20117 20118 20119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum300 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum300 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum301 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum301 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum301 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum302 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum302 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum302 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137015) =
      [(20117, 2), (20118, 2), (20119, 2)])

/-- Fully split scalar CSR row 137016, above 226007. -/
theorem row_137016 : ordinaryPi (FullData.A.row (137016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 226007) := ⟨Elkies28.K28Q006.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137016 : Fin 149155) 226007
    Elkies28.K28Q006.datum307.translatedRoot Elkies28.K28Q006.datum308.translatedRoot Elkies28.K28Q006.datum309.translatedRoot
    Elkies28.K28Q006.datum307.exponent Elkies28.K28Q006.datum308.exponent Elkies28.K28Q006.datum309.exponent
    Elkies28.K28Q006.datum307.root Elkies28.K28Q006.datum308.root Elkies28.K28Q006.datum309.root
    20124 20125 20126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum307 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum307 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum307 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum308 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum308 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum308 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum309 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum309 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum309 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137016) =
      [(20124, 2), (20125, 2), (20126, 2)])

/-- Fully split scalar CSR row 137017, above 226189. -/
theorem row_137017 : ordinaryPi (FullData.A.row (137017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 226189) := ⟨Elkies28.K28Q006.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137017 : Fin 149155) 226189
    Elkies28.K28Q006.datum314.translatedRoot Elkies28.K28Q006.datum315.translatedRoot Elkies28.K28Q006.datum316.translatedRoot
    Elkies28.K28Q006.datum314.exponent Elkies28.K28Q006.datum315.exponent Elkies28.K28Q006.datum316.exponent
    Elkies28.K28Q006.datum314.root Elkies28.K28Q006.datum315.root Elkies28.K28Q006.datum316.root
    20131 20132 20133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum314 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum314 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum314 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum315 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum315 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum315 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum316 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum316 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum316 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137017) =
      [(20131, 2), (20132, 2), (20133, 2)])

/-- Fully split scalar CSR row 137018, above 226217. -/
theorem row_137018 : ordinaryPi (FullData.A.row (137018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 226217) := ⟨Elkies28.K28Q006.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137018 : Fin 149155) 226217
    Elkies28.K28Q006.datum318.translatedRoot Elkies28.K28Q006.datum319.translatedRoot Elkies28.K28Q006.datum320.translatedRoot
    Elkies28.K28Q006.datum318.exponent Elkies28.K28Q006.datum319.exponent Elkies28.K28Q006.datum320.exponent
    Elkies28.K28Q006.datum318.root Elkies28.K28Q006.datum319.root Elkies28.K28Q006.datum320.root
    20135 20136 20137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum318 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum318 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum318 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum319 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum319 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum319 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum320 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum320 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum320 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137018) =
      [(20135, 2), (20136, 2), (20137, 2)])

/-- Fully split scalar CSR row 137019, above 226267. -/
theorem row_137019 : ordinaryPi (FullData.A.row (137019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 226267) := ⟨Elkies28.K28Q006.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137019 : Fin 149155) 226267
    Elkies28.K28Q006.datum323.translatedRoot Elkies28.K28Q006.datum324.translatedRoot Elkies28.K28Q006.datum325.translatedRoot
    Elkies28.K28Q006.datum323.exponent Elkies28.K28Q006.datum324.exponent Elkies28.K28Q006.datum325.exponent
    Elkies28.K28Q006.datum323.root Elkies28.K28Q006.datum324.root Elkies28.K28Q006.datum325.root
    20140 20141 20142
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum323 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum323 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum323 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum324 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum324 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum324 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum325 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum325 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum325 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20142, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137019) =
      [(20140, 2), (20141, 2), (20142, 2)])

/-- Fully split scalar CSR row 137020, above 226451. -/
theorem row_137020 : ordinaryPi (FullData.A.row (137020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 226451) := ⟨Elkies28.K28Q006.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137020 : Fin 149155) 226451
    Elkies28.K28Q006.datum333.translatedRoot Elkies28.K28Q006.datum334.translatedRoot Elkies28.K28Q006.datum335.translatedRoot
    Elkies28.K28Q006.datum333.exponent Elkies28.K28Q006.datum334.exponent Elkies28.K28Q006.datum335.exponent
    Elkies28.K28Q006.datum333.root Elkies28.K28Q006.datum334.root Elkies28.K28Q006.datum335.root
    20150 20151 20152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum333 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum333 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum333 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum334 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum334 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum334 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum335 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum335 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum335 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137020) =
      [(20150, 2), (20151, 2), (20152, 2)])

/-- Fully split scalar CSR row 137021, above 226453. -/
theorem row_137021 : ordinaryPi (FullData.A.row (137021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 226453) := ⟨Elkies28.K28Q006.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137021 : Fin 149155) 226453
    Elkies28.K28Q006.datum336.translatedRoot Elkies28.K28Q006.datum337.translatedRoot Elkies28.K28Q006.datum338.translatedRoot
    Elkies28.K28Q006.datum336.exponent Elkies28.K28Q006.datum337.exponent Elkies28.K28Q006.datum338.exponent
    Elkies28.K28Q006.datum336.root Elkies28.K28Q006.datum337.root Elkies28.K28Q006.datum338.root
    20153 20154 20155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum336 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum336 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum336 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum337 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum337 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum337 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum338 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum338 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum338 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137021) =
      [(20153, 2), (20154, 2), (20155, 2)])

/-- Fully split scalar CSR row 137022, above 226463. -/
theorem row_137022 : ordinaryPi (FullData.A.row (137022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 226463) := ⟨Elkies28.K28Q006.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137022 : Fin 149155) 226463
    Elkies28.K28Q006.datum339.translatedRoot Elkies28.K28Q006.datum340.translatedRoot Elkies28.K28Q006.datum341.translatedRoot
    Elkies28.K28Q006.datum339.exponent Elkies28.K28Q006.datum340.exponent Elkies28.K28Q006.datum341.exponent
    Elkies28.K28Q006.datum339.root Elkies28.K28Q006.datum340.root Elkies28.K28Q006.datum341.root
    20156 20157 20158
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum339 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum339 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum339 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum340 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum340 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum340 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum341 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum341 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum341 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20158, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137022) =
      [(20156, 2), (20157, 2), (20158, 2)])

/-- Fully split scalar CSR row 137023, above 226487. -/
theorem row_137023 : ordinaryPi (FullData.A.row (137023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 226487) := ⟨Elkies28.K28Q006.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137023 : Fin 149155) 226487
    Elkies28.K28Q006.datum343.translatedRoot Elkies28.K28Q006.datum344.translatedRoot Elkies28.K28Q006.datum345.translatedRoot
    Elkies28.K28Q006.datum343.exponent Elkies28.K28Q006.datum344.exponent Elkies28.K28Q006.datum345.exponent
    Elkies28.K28Q006.datum343.root Elkies28.K28Q006.datum344.root Elkies28.K28Q006.datum345.root
    20160 20161 20162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum343 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum343 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum343 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum344 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum344 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum345 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum345 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum345 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137023) =
      [(20160, 2), (20161, 2), (20162, 2)])

/-- Fully split scalar CSR row 137024, above 226631. -/
theorem row_137024 : ordinaryPi (FullData.A.row (137024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 226631) := ⟨Elkies28.K28Q006.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137024 : Fin 149155) 226631
    Elkies28.K28Q006.datum349.translatedRoot Elkies28.K28Q006.datum350.translatedRoot Elkies28.K28Q006.datum351.translatedRoot
    Elkies28.K28Q006.datum349.exponent Elkies28.K28Q006.datum350.exponent Elkies28.K28Q006.datum351.exponent
    Elkies28.K28Q006.datum349.root Elkies28.K28Q006.datum350.root Elkies28.K28Q006.datum351.root
    20166 20167 20168
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum349 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum349 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum349 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum350 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum350 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum350 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum351 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum351 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum351 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20168, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137024) =
      [(20166, 2), (20167, 2), (20168, 2)])

/-- Fully split scalar CSR row 137025, above 226777. -/
theorem row_137025 : ordinaryPi (FullData.A.row (137025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 226777) := ⟨Elkies28.K28Q006.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137025 : Fin 149155) 226777
    Elkies28.K28Q006.datum357.translatedRoot Elkies28.K28Q006.datum358.translatedRoot Elkies28.K28Q006.datum359.translatedRoot
    Elkies28.K28Q006.datum357.exponent Elkies28.K28Q006.datum358.exponent Elkies28.K28Q006.datum359.exponent
    Elkies28.K28Q006.datum357.root Elkies28.K28Q006.datum358.root Elkies28.K28Q006.datum359.root
    20174 20175 20176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum357 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum357 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum357 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum358 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum358 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum358 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum359 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum359 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum359 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137025) =
      [(20174, 2), (20175, 2), (20176, 2)])

/-- Fully split scalar CSR row 137026, above 226783. -/
theorem row_137026 : ordinaryPi (FullData.A.row (137026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 226783) := ⟨Elkies28.K28Q006.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137026 : Fin 149155) 226783
    Elkies28.K28Q006.datum360.translatedRoot Elkies28.K28Q006.datum361.translatedRoot Elkies28.K28Q006.datum362.translatedRoot
    Elkies28.K28Q006.datum360.exponent Elkies28.K28Q006.datum361.exponent Elkies28.K28Q006.datum362.exponent
    Elkies28.K28Q006.datum360.root Elkies28.K28Q006.datum361.root Elkies28.K28Q006.datum362.root
    20177 20178 20179
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum360 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum360 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum360 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum361 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum361 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum361 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum362 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum362 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum362 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20179, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137026) =
      [(20177, 2), (20178, 2), (20179, 2)])

/-- Fully split scalar CSR row 137027, above 227011. -/
theorem row_137027 : ordinaryPi (FullData.A.row (137027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 227011) := ⟨Elkies28.K28Q006.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137027 : Fin 149155) 227011
    Elkies28.K28Q006.datum374.translatedRoot Elkies28.K28Q006.datum375.translatedRoot Elkies28.K28Q006.datum376.translatedRoot
    Elkies28.K28Q006.datum374.exponent Elkies28.K28Q006.datum375.exponent Elkies28.K28Q006.datum376.exponent
    Elkies28.K28Q006.datum374.root Elkies28.K28Q006.datum375.root Elkies28.K28Q006.datum376.root
    20191 20192 20193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum374 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum374 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum374 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum375 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum375 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum375 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum376 ∈ Elkies28.K28C100.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum376 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum376 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137027) =
      [(20191, 2), (20192, 2), (20193, 2)])

/-- Fully split scalar CSR row 137028, above 227453. -/
theorem row_137028 : ordinaryPi (FullData.A.row (137028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 227453) := ⟨Elkies28.K28Q006.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137028 : Fin 149155) 227453
    Elkies28.K28Q006.datum399.translatedRoot Elkies28.K28Q007.datum000.translatedRoot Elkies28.K28Q007.datum001.translatedRoot
    Elkies28.K28Q006.datum399.exponent Elkies28.K28Q007.datum000.exponent Elkies28.K28Q007.datum001.exponent
    Elkies28.K28Q006.datum399.root Elkies28.K28Q007.datum000.root Elkies28.K28Q007.datum001.root
    20216 20217 20218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum399 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum399 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum399 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum000 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum000 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum001 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum001 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137028) =
      [(20216, 2), (20217, 2), (20218, 2)])

/-- Fully split scalar CSR row 137029, above 227533. -/
theorem row_137029 : ordinaryPi (FullData.A.row (137029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 227533) := ⟨Elkies28.K28Q007.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137029 : Fin 149155) 227533
    Elkies28.K28Q007.datum009.translatedRoot Elkies28.K28Q007.datum010.translatedRoot Elkies28.K28Q007.datum011.translatedRoot
    Elkies28.K28Q007.datum009.exponent Elkies28.K28Q007.datum010.exponent Elkies28.K28Q007.datum011.exponent
    Elkies28.K28Q007.datum009.root Elkies28.K28Q007.datum010.root Elkies28.K28Q007.datum011.root
    20226 20227 20228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum009 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum009 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum010 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum010 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum011 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum011 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137029) =
      [(20226, 2), (20227, 2), (20228, 2)])

/-- Fully split scalar CSR row 137030, above 227569. -/
theorem row_137030 : ordinaryPi (FullData.A.row (137030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 227569) := ⟨Elkies28.K28Q007.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137030 : Fin 149155) 227569
    Elkies28.K28Q007.datum013.translatedRoot Elkies28.K28Q007.datum014.translatedRoot Elkies28.K28Q007.datum015.translatedRoot
    Elkies28.K28Q007.datum013.exponent Elkies28.K28Q007.datum014.exponent Elkies28.K28Q007.datum015.exponent
    Elkies28.K28Q007.datum013.root Elkies28.K28Q007.datum014.root Elkies28.K28Q007.datum015.root
    20230 20231 20232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum013 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum013 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum014 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum014 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum015 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum015 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137030) =
      [(20230, 2), (20231, 2), (20232, 2)])

/-- Fully split scalar CSR row 137031, above 227597. -/
theorem row_137031 : ordinaryPi (FullData.A.row (137031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 227597) := ⟨Elkies28.K28Q007.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137031 : Fin 149155) 227597
    Elkies28.K28Q007.datum016.translatedRoot Elkies28.K28Q007.datum017.translatedRoot Elkies28.K28Q007.datum018.translatedRoot
    Elkies28.K28Q007.datum016.exponent Elkies28.K28Q007.datum017.exponent Elkies28.K28Q007.datum018.exponent
    Elkies28.K28Q007.datum016.root Elkies28.K28Q007.datum017.root Elkies28.K28Q007.datum018.root
    20233 20234 20235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum016 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum016 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum017 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum017 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum018 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum018 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137031) =
      [(20233, 2), (20234, 2), (20235, 2)])

/-- Fully split scalar CSR row 137032, above 227609. -/
theorem row_137032 : ordinaryPi (FullData.A.row (137032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 227609) := ⟨Elkies28.K28Q007.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137032 : Fin 149155) 227609
    Elkies28.K28Q007.datum020.translatedRoot Elkies28.K28Q007.datum021.translatedRoot Elkies28.K28Q007.datum022.translatedRoot
    Elkies28.K28Q007.datum020.exponent Elkies28.K28Q007.datum021.exponent Elkies28.K28Q007.datum022.exponent
    Elkies28.K28Q007.datum020.root Elkies28.K28Q007.datum021.root Elkies28.K28Q007.datum022.root
    20237 20238 20239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum020 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum020 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum021 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum021 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum022 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum022 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137032) =
      [(20237, 2), (20238, 2), (20239, 2)])

/-- Fully split scalar CSR row 137033, above 227629. -/
theorem row_137033 : ordinaryPi (FullData.A.row (137033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 227629) := ⟨Elkies28.K28Q007.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137033 : Fin 149155) 227629
    Elkies28.K28Q007.datum024.translatedRoot Elkies28.K28Q007.datum025.translatedRoot Elkies28.K28Q007.datum026.translatedRoot
    Elkies28.K28Q007.datum024.exponent Elkies28.K28Q007.datum025.exponent Elkies28.K28Q007.datum026.exponent
    Elkies28.K28Q007.datum024.root Elkies28.K28Q007.datum025.root Elkies28.K28Q007.datum026.root
    20241 20242 20243
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum024 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum024 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum025 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum025 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum026 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum026 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20243, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137033) =
      [(20241, 2), (20242, 2), (20243, 2)])

/-- Fully split scalar CSR row 137034, above 227653. -/
theorem row_137034 : ordinaryPi (FullData.A.row (137034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 227653) := ⟨Elkies28.K28Q007.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137034 : Fin 149155) 227653
    Elkies28.K28Q007.datum028.translatedRoot Elkies28.K28Q007.datum029.translatedRoot Elkies28.K28Q007.datum030.translatedRoot
    Elkies28.K28Q007.datum028.exponent Elkies28.K28Q007.datum029.exponent Elkies28.K28Q007.datum030.exponent
    Elkies28.K28Q007.datum028.root Elkies28.K28Q007.datum029.root Elkies28.K28Q007.datum030.root
    20245 20246 20247
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum028 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum028 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum029 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum029 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum030 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum030 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20247, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137034) =
      [(20245, 2), (20246, 2), (20247, 2)])

/-- Fully split scalar CSR row 137035, above 227663. -/
theorem row_137035 : ordinaryPi (FullData.A.row (137035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 227663) := ⟨Elkies28.K28Q007.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137035 : Fin 149155) 227663
    Elkies28.K28Q007.datum031.translatedRoot Elkies28.K28Q007.datum032.translatedRoot Elkies28.K28Q007.datum033.translatedRoot
    Elkies28.K28Q007.datum031.exponent Elkies28.K28Q007.datum032.exponent Elkies28.K28Q007.datum033.exponent
    Elkies28.K28Q007.datum031.root Elkies28.K28Q007.datum032.root Elkies28.K28Q007.datum033.root
    20248 20249 20250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum031 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum031 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum032 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum032 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum033 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum033 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137035) =
      [(20248, 2), (20249, 2), (20250, 2)])

/-- Fully split scalar CSR row 137036, above 227693. -/
theorem row_137036 : ordinaryPi (FullData.A.row (137036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 227693) := ⟨Elkies28.K28Q007.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137036 : Fin 149155) 227693
    Elkies28.K28Q007.datum034.translatedRoot Elkies28.K28Q007.datum035.translatedRoot Elkies28.K28Q007.datum036.translatedRoot
    Elkies28.K28Q007.datum034.exponent Elkies28.K28Q007.datum035.exponent Elkies28.K28Q007.datum036.exponent
    Elkies28.K28Q007.datum034.root Elkies28.K28Q007.datum035.root Elkies28.K28Q007.datum036.root
    20251 20252 20253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum034 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum034 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum035 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum035 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum036 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum036 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137036) =
      [(20251, 2), (20252, 2), (20253, 2)])

/-- Fully split scalar CSR row 137037, above 227849. -/
theorem row_137037 : ordinaryPi (FullData.A.row (137037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 227849) := ⟨Elkies28.K28Q007.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137037 : Fin 149155) 227849
    Elkies28.K28Q007.datum043.translatedRoot Elkies28.K28Q007.datum044.translatedRoot Elkies28.K28Q007.datum045.translatedRoot
    Elkies28.K28Q007.datum043.exponent Elkies28.K28Q007.datum044.exponent Elkies28.K28Q007.datum045.exponent
    Elkies28.K28Q007.datum043.root Elkies28.K28Q007.datum044.root Elkies28.K28Q007.datum045.root
    20260 20261 20262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum043 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum043 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum044 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum044 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum045 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum045 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137037) =
      [(20260, 2), (20261, 2), (20262, 2)])

/-- Fully split scalar CSR row 137038, above 227977. -/
theorem row_137038 : ordinaryPi (FullData.A.row (137038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 227977) := ⟨Elkies28.K28Q007.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137038 : Fin 149155) 227977
    Elkies28.K28Q007.datum050.translatedRoot Elkies28.K28Q007.datum051.translatedRoot Elkies28.K28Q007.datum052.translatedRoot
    Elkies28.K28Q007.datum050.exponent Elkies28.K28Q007.datum051.exponent Elkies28.K28Q007.datum052.exponent
    Elkies28.K28Q007.datum050.root Elkies28.K28Q007.datum051.root Elkies28.K28Q007.datum052.root
    20267 20268 20269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum050 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum050 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum051 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum051 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum051 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum052 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum052 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum052 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137038) =
      [(20267, 2), (20268, 2), (20269, 2)])

/-- Fully split scalar CSR row 137039, above 228139. -/
theorem row_137039 : ordinaryPi (FullData.A.row (137039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 228139) := ⟨Elkies28.K28Q007.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137039 : Fin 149155) 228139
    Elkies28.K28Q007.datum064.translatedRoot Elkies28.K28Q007.datum065.translatedRoot Elkies28.K28Q007.datum066.translatedRoot
    Elkies28.K28Q007.datum064.exponent Elkies28.K28Q007.datum065.exponent Elkies28.K28Q007.datum066.exponent
    Elkies28.K28Q007.datum064.root Elkies28.K28Q007.datum065.root Elkies28.K28Q007.datum066.root
    20281 20282 20283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum064 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum064 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum065 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum065 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum066 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum066 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137039) =
      [(20281, 2), (20282, 2), (20283, 2)])

/-- Fully split scalar CSR row 137040, above 228197. -/
theorem row_137040 : ordinaryPi (FullData.A.row (137040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 228197) := ⟨Elkies28.K28Q007.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137040 : Fin 149155) 228197
    Elkies28.K28Q007.datum068.translatedRoot Elkies28.K28Q007.datum069.translatedRoot Elkies28.K28Q007.datum070.translatedRoot
    Elkies28.K28Q007.datum068.exponent Elkies28.K28Q007.datum069.exponent Elkies28.K28Q007.datum070.exponent
    Elkies28.K28Q007.datum068.root Elkies28.K28Q007.datum069.root Elkies28.K28Q007.datum070.root
    20285 20286 20287
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum068 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum068 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum069 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum069 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum070 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum070 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20287, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137040) =
      [(20285, 2), (20286, 2), (20287, 2)])

/-- Fully split scalar CSR row 137041, above 228199. -/
theorem row_137041 : ordinaryPi (FullData.A.row (137041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 228199) := ⟨Elkies28.K28Q007.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137041 : Fin 149155) 228199
    Elkies28.K28Q007.datum071.translatedRoot Elkies28.K28Q007.datum072.translatedRoot Elkies28.K28Q007.datum073.translatedRoot
    Elkies28.K28Q007.datum071.exponent Elkies28.K28Q007.datum072.exponent Elkies28.K28Q007.datum073.exponent
    Elkies28.K28Q007.datum071.root Elkies28.K28Q007.datum072.root Elkies28.K28Q007.datum073.root
    20288 20289 20290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum071 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum071 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum072 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum072 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum073 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum073 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137041) =
      [(20288, 2), (20289, 2), (20290, 2)])

/-- Fully split scalar CSR row 137042, above 228223. -/
theorem row_137042 : ordinaryPi (FullData.A.row (137042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 228223) := ⟨Elkies28.K28Q007.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137042 : Fin 149155) 228223
    Elkies28.K28Q007.datum075.translatedRoot Elkies28.K28Q007.datum076.translatedRoot Elkies28.K28Q007.datum077.translatedRoot
    Elkies28.K28Q007.datum075.exponent Elkies28.K28Q007.datum076.exponent Elkies28.K28Q007.datum077.exponent
    Elkies28.K28Q007.datum075.root Elkies28.K28Q007.datum076.root Elkies28.K28Q007.datum077.root
    20292 20293 20294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum075 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum075 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum076 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum076 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum077 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum077 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum077 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137042) =
      [(20292, 2), (20293, 2), (20294, 2)])

/-- Fully split scalar CSR row 137043, above 228281. -/
theorem row_137043 : ordinaryPi (FullData.A.row (137043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 228281) := ⟨Elkies28.K28Q007.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137043 : Fin 149155) 228281
    Elkies28.K28Q007.datum080.translatedRoot Elkies28.K28Q007.datum081.translatedRoot Elkies28.K28Q007.datum082.translatedRoot
    Elkies28.K28Q007.datum080.exponent Elkies28.K28Q007.datum081.exponent Elkies28.K28Q007.datum082.exponent
    Elkies28.K28Q007.datum080.root Elkies28.K28Q007.datum081.root Elkies28.K28Q007.datum082.root
    20297 20298 20299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum080 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum080 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum080 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum081 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum081 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum081 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum082 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum082 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137043) =
      [(20297, 2), (20298, 2), (20299, 2)])

/-- Fully split scalar CSR row 137044, above 228311. -/
theorem row_137044 : ordinaryPi (FullData.A.row (137044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 228311) := ⟨Elkies28.K28Q007.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137044 : Fin 149155) 228311
    Elkies28.K28Q007.datum084.translatedRoot Elkies28.K28Q007.datum085.translatedRoot Elkies28.K28Q007.datum086.translatedRoot
    Elkies28.K28Q007.datum084.exponent Elkies28.K28Q007.datum085.exponent Elkies28.K28Q007.datum086.exponent
    Elkies28.K28Q007.datum084.root Elkies28.K28Q007.datum085.root Elkies28.K28Q007.datum086.root
    20301 20302 20303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum084 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum084 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum085 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum085 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum086 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum086 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137044) =
      [(20301, 2), (20302, 2), (20303, 2)])

/-- Fully split scalar CSR row 137045, above 228359. -/
theorem row_137045 : ordinaryPi (FullData.A.row (137045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 228359) := ⟨Elkies28.K28Q007.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137045 : Fin 149155) 228359
    Elkies28.K28Q007.datum089.translatedRoot Elkies28.K28Q007.datum090.translatedRoot Elkies28.K28Q007.datum091.translatedRoot
    Elkies28.K28Q007.datum089.exponent Elkies28.K28Q007.datum090.exponent Elkies28.K28Q007.datum091.exponent
    Elkies28.K28Q007.datum089.root Elkies28.K28Q007.datum090.root Elkies28.K28Q007.datum091.root
    20306 20307 20308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum089 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum089 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum089 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum090 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum090 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum091 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum091 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137045) =
      [(20306, 2), (20307, 2), (20308, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
