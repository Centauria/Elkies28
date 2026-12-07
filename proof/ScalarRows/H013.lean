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
/-- Fully split scalar CSR row 134946, above 78977. -/
theorem row_134946 : ordinaryPi (FullData.A.row (134946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 78977) := ⟨Elkies28.K28R038.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134946 : Fin 149155) 78977
    Elkies28.K28R038.datum154.translatedRoot Elkies28.K28R038.datum155.translatedRoot Elkies28.K28R038.datum156.translatedRoot
    Elkies28.K28R038.datum154.exponent Elkies28.K28R038.datum155.exponent Elkies28.K28R038.datum156.exponent
    Elkies28.K28R038.datum154.root Elkies28.K28R038.datum155.root Elkies28.K28R038.datum156.root
    7771 7772 7773
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum154 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum154 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum155 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum155 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum156 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum156 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7773, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134946) =
      [(7771, 2), (7772, 2), (7773, 2)])

/-- Fully split scalar CSR row 134947, above 79087. -/
theorem row_134947 : ordinaryPi (FullData.A.row (134947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79087) := ⟨Elkies28.K28R038.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134947 : Fin 149155) 79087
    Elkies28.K28R038.datum161.translatedRoot Elkies28.K28R038.datum162.translatedRoot Elkies28.K28R038.datum163.translatedRoot
    Elkies28.K28R038.datum161.exponent Elkies28.K28R038.datum162.exponent Elkies28.K28R038.datum163.exponent
    Elkies28.K28R038.datum161.root Elkies28.K28R038.datum162.root Elkies28.K28R038.datum163.root
    7778 7779 7780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum161 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum161 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum162 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum162 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum163 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum163 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134947) =
      [(7778, 2), (7779, 2), (7780, 2)])

/-- Fully split scalar CSR row 134948, above 79103. -/
theorem row_134948 : ordinaryPi (FullData.A.row (134948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79103) := ⟨Elkies28.K28R038.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134948 : Fin 149155) 79103
    Elkies28.K28R038.datum164.translatedRoot Elkies28.K28R038.datum165.translatedRoot Elkies28.K28R038.datum166.translatedRoot
    Elkies28.K28R038.datum164.exponent Elkies28.K28R038.datum165.exponent Elkies28.K28R038.datum166.exponent
    Elkies28.K28R038.datum164.root Elkies28.K28R038.datum165.root Elkies28.K28R038.datum166.root
    7781 7782 7783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum164 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum164 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum165 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum165 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum166 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum166 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134948) =
      [(7781, 2), (7782, 2), (7783, 2)])

/-- Fully split scalar CSR row 134949, above 79147. -/
theorem row_134949 : ordinaryPi (FullData.A.row (134949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79147) := ⟨Elkies28.K28R038.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134949 : Fin 149155) 79147
    Elkies28.K28R038.datum168.translatedRoot Elkies28.K28R038.datum169.translatedRoot Elkies28.K28R038.datum170.translatedRoot
    Elkies28.K28R038.datum168.exponent Elkies28.K28R038.datum169.exponent Elkies28.K28R038.datum170.exponent
    Elkies28.K28R038.datum168.root Elkies28.K28R038.datum169.root Elkies28.K28R038.datum170.root
    7785 7786 7787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum168 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum168 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum169 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum169 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum170 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum170 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134949) =
      [(7785, 2), (7786, 2), (7787, 2)])

/-- Fully split scalar CSR row 134950, above 79151. -/
theorem row_134950 : ordinaryPi (FullData.A.row (134950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79151) := ⟨Elkies28.K28R038.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134950 : Fin 149155) 79151
    Elkies28.K28R038.datum171.translatedRoot Elkies28.K28R038.datum172.translatedRoot Elkies28.K28R038.datum173.translatedRoot
    Elkies28.K28R038.datum171.exponent Elkies28.K28R038.datum172.exponent Elkies28.K28R038.datum173.exponent
    Elkies28.K28R038.datum171.root Elkies28.K28R038.datum172.root Elkies28.K28R038.datum173.root
    7788 7789 7790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum171 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum171 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum172 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum172 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum173 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum173 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134950) =
      [(7788, 2), (7789, 2), (7790, 2)])

/-- Fully split scalar CSR row 134951, above 79201. -/
theorem row_134951 : ordinaryPi (FullData.A.row (134951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79201) := ⟨Elkies28.K28R038.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134951 : Fin 149155) 79201
    Elkies28.K28R038.datum176.translatedRoot Elkies28.K28R038.datum177.translatedRoot Elkies28.K28R038.datum178.translatedRoot
    Elkies28.K28R038.datum176.exponent Elkies28.K28R038.datum177.exponent Elkies28.K28R038.datum178.exponent
    Elkies28.K28R038.datum176.root Elkies28.K28R038.datum177.root Elkies28.K28R038.datum178.root
    7793 7794 7795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum176 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum176 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum177 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum177 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum178 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum178 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134951) =
      [(7793, 2), (7794, 2), (7795, 2)])

/-- Fully split scalar CSR row 134952, above 79279. -/
theorem row_134952 : ordinaryPi (FullData.A.row (134952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79279) := ⟨Elkies28.K28R038.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134952 : Fin 149155) 79279
    Elkies28.K28R038.datum182.translatedRoot Elkies28.K28R038.datum183.translatedRoot Elkies28.K28R038.datum184.translatedRoot
    Elkies28.K28R038.datum182.exponent Elkies28.K28R038.datum183.exponent Elkies28.K28R038.datum184.exponent
    Elkies28.K28R038.datum182.root Elkies28.K28R038.datum183.root Elkies28.K28R038.datum184.root
    7799 7800 7801
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum182 ∈ Elkies28.K28C038.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum182 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum183 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum183 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum184 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum184 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7801, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134952) =
      [(7799, 2), (7800, 2), (7801, 2)])

/-- Fully split scalar CSR row 134953, above 79319. -/
theorem row_134953 : ordinaryPi (FullData.A.row (134953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79319) := ⟨Elkies28.K28R038.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134953 : Fin 149155) 79319
    Elkies28.K28R038.datum187.translatedRoot Elkies28.K28R038.datum188.translatedRoot Elkies28.K28R038.datum189.translatedRoot
    Elkies28.K28R038.datum187.exponent Elkies28.K28R038.datum188.exponent Elkies28.K28R038.datum189.exponent
    Elkies28.K28R038.datum187.root Elkies28.K28R038.datum188.root Elkies28.K28R038.datum189.root
    7804 7805 7806
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum187 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum187 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum188 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum188 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum189 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum189 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7806, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134953) =
      [(7804, 2), (7805, 2), (7806, 2)])

/-- Fully split scalar CSR row 134954, above 79333. -/
theorem row_134954 : ordinaryPi (FullData.A.row (134954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79333) := ⟨Elkies28.K28R038.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134954 : Fin 149155) 79333
    Elkies28.K28R038.datum190.translatedRoot Elkies28.K28R038.datum191.translatedRoot Elkies28.K28R038.datum192.translatedRoot
    Elkies28.K28R038.datum190.exponent Elkies28.K28R038.datum191.exponent Elkies28.K28R038.datum192.exponent
    Elkies28.K28R038.datum190.root Elkies28.K28R038.datum191.root Elkies28.K28R038.datum192.root
    7807 7808 7809
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum190 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum190 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum191 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum191 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum192 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum192 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7809, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134954) =
      [(7807, 2), (7808, 2), (7809, 2)])

/-- Fully split scalar CSR row 134955, above 79337. -/
theorem row_134955 : ordinaryPi (FullData.A.row (134955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79337) := ⟨Elkies28.K28R038.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134955 : Fin 149155) 79337
    Elkies28.K28R038.datum193.translatedRoot Elkies28.K28R038.datum194.translatedRoot Elkies28.K28R038.datum195.translatedRoot
    Elkies28.K28R038.datum193.exponent Elkies28.K28R038.datum194.exponent Elkies28.K28R038.datum195.exponent
    Elkies28.K28R038.datum193.root Elkies28.K28R038.datum194.root Elkies28.K28R038.datum195.root
    7810 7811 7812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum193 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum193 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum194 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum194 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum195 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum195 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134955) =
      [(7810, 2), (7811, 2), (7812, 2)])

/-- Fully split scalar CSR row 134956, above 79393. -/
theorem row_134956 : ordinaryPi (FullData.A.row (134956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79393) := ⟨Elkies28.K28R038.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134956 : Fin 149155) 79393
    Elkies28.K28R038.datum199.translatedRoot Elkies28.K28R039.datum000.translatedRoot Elkies28.K28R039.datum001.translatedRoot
    Elkies28.K28R038.datum199.exponent Elkies28.K28R039.datum000.exponent Elkies28.K28R039.datum001.exponent
    Elkies28.K28R038.datum199.root Elkies28.K28R039.datum000.root Elkies28.K28R039.datum001.root
    7816 7817 7818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum199 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum199 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum000 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum000 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum001 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum001 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134956) =
      [(7816, 2), (7817, 2), (7818, 2)])

/-- Fully split scalar CSR row 134957, above 79427. -/
theorem row_134957 : ordinaryPi (FullData.A.row (134957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79427) := ⟨Elkies28.K28R039.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134957 : Fin 149155) 79427
    Elkies28.K28R039.datum002.translatedRoot Elkies28.K28R039.datum003.translatedRoot Elkies28.K28R039.datum004.translatedRoot
    Elkies28.K28R039.datum002.exponent Elkies28.K28R039.datum003.exponent Elkies28.K28R039.datum004.exponent
    Elkies28.K28R039.datum002.root Elkies28.K28R039.datum003.root Elkies28.K28R039.datum004.root
    7819 7820 7821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum002 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum002 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum003 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum003 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum004 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum004 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134957) =
      [(7819, 2), (7820, 2), (7821, 2)])

/-- Fully split scalar CSR row 134958, above 79433. -/
theorem row_134958 : ordinaryPi (FullData.A.row (134958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79433) := ⟨Elkies28.K28R039.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134958 : Fin 149155) 79433
    Elkies28.K28R039.datum005.translatedRoot Elkies28.K28R039.datum006.translatedRoot Elkies28.K28R039.datum007.translatedRoot
    Elkies28.K28R039.datum005.exponent Elkies28.K28R039.datum006.exponent Elkies28.K28R039.datum007.exponent
    Elkies28.K28R039.datum005.root Elkies28.K28R039.datum006.root Elkies28.K28R039.datum007.root
    7822 7823 7824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum005 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum005 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum006 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum006 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum007 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum007 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134958) =
      [(7822, 2), (7823, 2), (7824, 2)])

/-- Fully split scalar CSR row 134959, above 79589. -/
theorem row_134959 : ordinaryPi (FullData.A.row (134959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79589) := ⟨Elkies28.K28R039.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134959 : Fin 149155) 79589
    Elkies28.K28R039.datum012.translatedRoot Elkies28.K28R039.datum013.translatedRoot Elkies28.K28R039.datum014.translatedRoot
    Elkies28.K28R039.datum012.exponent Elkies28.K28R039.datum013.exponent Elkies28.K28R039.datum014.exponent
    Elkies28.K28R039.datum012.root Elkies28.K28R039.datum013.root Elkies28.K28R039.datum014.root
    7829 7830 7831
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum012 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum012 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum013 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum013 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum014 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum014 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7831, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134959) =
      [(7829, 2), (7830, 2), (7831, 2)])

/-- Fully split scalar CSR row 134960, above 79621. -/
theorem row_134960 : ordinaryPi (FullData.A.row (134960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79621) := ⟨Elkies28.K28R039.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134960 : Fin 149155) 79621
    Elkies28.K28R039.datum017.translatedRoot Elkies28.K28R039.datum018.translatedRoot Elkies28.K28R039.datum019.translatedRoot
    Elkies28.K28R039.datum017.exponent Elkies28.K28R039.datum018.exponent Elkies28.K28R039.datum019.exponent
    Elkies28.K28R039.datum017.root Elkies28.K28R039.datum018.root Elkies28.K28R039.datum019.root
    7834 7835 7836
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum017 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum017 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum018 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum018 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum019 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum019 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7836, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134960) =
      [(7834, 2), (7835, 2), (7836, 2)])

/-- Fully split scalar CSR row 134961, above 79631. -/
theorem row_134961 : ordinaryPi (FullData.A.row (134961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79631) := ⟨Elkies28.K28R039.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134961 : Fin 149155) 79631
    Elkies28.K28R039.datum021.translatedRoot Elkies28.K28R039.datum022.translatedRoot Elkies28.K28R039.datum023.translatedRoot
    Elkies28.K28R039.datum021.exponent Elkies28.K28R039.datum022.exponent Elkies28.K28R039.datum023.exponent
    Elkies28.K28R039.datum021.root Elkies28.K28R039.datum022.root Elkies28.K28R039.datum023.root
    7838 7839 7840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum021 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum021 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum022 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum022 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum023 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum023 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134961) =
      [(7838, 2), (7839, 2), (7840, 2)])

/-- Fully split scalar CSR row 134962, above 79669. -/
theorem row_134962 : ordinaryPi (FullData.A.row (134962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79669) := ⟨Elkies28.K28R039.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134962 : Fin 149155) 79669
    Elkies28.K28R039.datum025.translatedRoot Elkies28.K28R039.datum026.translatedRoot Elkies28.K28R039.datum027.translatedRoot
    Elkies28.K28R039.datum025.exponent Elkies28.K28R039.datum026.exponent Elkies28.K28R039.datum027.exponent
    Elkies28.K28R039.datum025.root Elkies28.K28R039.datum026.root Elkies28.K28R039.datum027.root
    7842 7843 7844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum025 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum025 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum026 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum026 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum027 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum027 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134962) =
      [(7842, 2), (7843, 2), (7844, 2)])

/-- Fully split scalar CSR row 134963, above 79691. -/
theorem row_134963 : ordinaryPi (FullData.A.row (134963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79691) := ⟨Elkies28.K28R039.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134963 : Fin 149155) 79691
    Elkies28.K28R039.datum029.translatedRoot Elkies28.K28R039.datum030.translatedRoot Elkies28.K28R039.datum031.translatedRoot
    Elkies28.K28R039.datum029.exponent Elkies28.K28R039.datum030.exponent Elkies28.K28R039.datum031.exponent
    Elkies28.K28R039.datum029.root Elkies28.K28R039.datum030.root Elkies28.K28R039.datum031.root
    7846 7847 7848
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum029 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum029 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum030 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum030 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum031 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum031 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7848, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134963) =
      [(7846, 2), (7847, 2), (7848, 2)])

/-- Fully split scalar CSR row 134964, above 79769. -/
theorem row_134964 : ordinaryPi (FullData.A.row (134964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79769) := ⟨Elkies28.K28R039.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134964 : Fin 149155) 79769
    Elkies28.K28R039.datum034.translatedRoot Elkies28.K28R039.datum035.translatedRoot Elkies28.K28R039.datum036.translatedRoot
    Elkies28.K28R039.datum034.exponent Elkies28.K28R039.datum035.exponent Elkies28.K28R039.datum036.exponent
    Elkies28.K28R039.datum034.root Elkies28.K28R039.datum035.root Elkies28.K28R039.datum036.root
    7851 7852 7853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum034 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum034 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum035 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum035 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum036 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum036 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134964) =
      [(7851, 2), (7852, 2), (7853, 2)])

/-- Fully split scalar CSR row 134965, above 79813. -/
theorem row_134965 : ordinaryPi (FullData.A.row (134965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79813) := ⟨Elkies28.K28R039.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134965 : Fin 149155) 79813
    Elkies28.K28R039.datum038.translatedRoot Elkies28.K28R039.datum039.translatedRoot Elkies28.K28R039.datum040.translatedRoot
    Elkies28.K28R039.datum038.exponent Elkies28.K28R039.datum039.exponent Elkies28.K28R039.datum040.exponent
    Elkies28.K28R039.datum038.root Elkies28.K28R039.datum039.root Elkies28.K28R039.datum040.root
    7855 7856 7857
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum038 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum038 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum039 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum039 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum040 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum040 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7857, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134965) =
      [(7855, 2), (7856, 2), (7857, 2)])

/-- Fully split scalar CSR row 134966, above 79861. -/
theorem row_134966 : ordinaryPi (FullData.A.row (134966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79861) := ⟨Elkies28.K28R039.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134966 : Fin 149155) 79861
    Elkies28.K28R039.datum044.translatedRoot Elkies28.K28R039.datum045.translatedRoot Elkies28.K28R039.datum046.translatedRoot
    Elkies28.K28R039.datum044.exponent Elkies28.K28R039.datum045.exponent Elkies28.K28R039.datum046.exponent
    Elkies28.K28R039.datum044.root Elkies28.K28R039.datum045.root Elkies28.K28R039.datum046.root
    7861 7862 7863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum044 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum044 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum045 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum045 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum046 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum046 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134966) =
      [(7861, 2), (7862, 2), (7863, 2)])

/-- Fully split scalar CSR row 134967, above 79873. -/
theorem row_134967 : ordinaryPi (FullData.A.row (134967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79873) := ⟨Elkies28.K28R039.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134967 : Fin 149155) 79873
    Elkies28.K28R039.datum048.translatedRoot Elkies28.K28R039.datum049.translatedRoot Elkies28.K28R039.datum050.translatedRoot
    Elkies28.K28R039.datum048.exponent Elkies28.K28R039.datum049.exponent Elkies28.K28R039.datum050.exponent
    Elkies28.K28R039.datum048.root Elkies28.K28R039.datum049.root Elkies28.K28R039.datum050.root
    7865 7866 7867
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum048 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum048 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum049 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum049 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum050 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum050 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7867, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134967) =
      [(7865, 2), (7866, 2), (7867, 2)])

/-- Fully split scalar CSR row 134968, above 79901. -/
theorem row_134968 : ordinaryPi (FullData.A.row (134968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 79901) := ⟨Elkies28.K28R039.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134968 : Fin 149155) 79901
    Elkies28.K28R039.datum051.translatedRoot Elkies28.K28R039.datum052.translatedRoot Elkies28.K28R039.datum053.translatedRoot
    Elkies28.K28R039.datum051.exponent Elkies28.K28R039.datum052.exponent Elkies28.K28R039.datum053.exponent
    Elkies28.K28R039.datum051.root Elkies28.K28R039.datum052.root Elkies28.K28R039.datum053.root
    7868 7869 7870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum051 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum051 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum052 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum052 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum053 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum053 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134968) =
      [(7868, 2), (7869, 2), (7870, 2)])

/-- Fully split scalar CSR row 134969, above 80039. -/
theorem row_134969 : ordinaryPi (FullData.A.row (134969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80039) := ⟨Elkies28.K28R039.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134969 : Fin 149155) 80039
    Elkies28.K28R039.datum061.translatedRoot Elkies28.K28R039.datum062.translatedRoot Elkies28.K28R039.datum063.translatedRoot
    Elkies28.K28R039.datum061.exponent Elkies28.K28R039.datum062.exponent Elkies28.K28R039.datum063.exponent
    Elkies28.K28R039.datum061.root Elkies28.K28R039.datum062.root Elkies28.K28R039.datum063.root
    7878 7879 7880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum061 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum061 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum062 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum062 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum063 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum063 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134969) =
      [(7878, 2), (7879, 2), (7880, 2)])

/-- Fully split scalar CSR row 134970, above 80051. -/
theorem row_134970 : ordinaryPi (FullData.A.row (134970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80051) := ⟨Elkies28.K28R039.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134970 : Fin 149155) 80051
    Elkies28.K28R039.datum064.translatedRoot Elkies28.K28R039.datum065.translatedRoot Elkies28.K28R039.datum066.translatedRoot
    Elkies28.K28R039.datum064.exponent Elkies28.K28R039.datum065.exponent Elkies28.K28R039.datum066.exponent
    Elkies28.K28R039.datum064.root Elkies28.K28R039.datum065.root Elkies28.K28R039.datum066.root
    7881 7882 7883
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum064 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum064 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum065 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum065 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum066 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum066 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7883, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134970) =
      [(7881, 2), (7882, 2), (7883, 2)])

/-- Fully split scalar CSR row 134971, above 80167. -/
theorem row_134971 : ordinaryPi (FullData.A.row (134971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80167) := ⟨Elkies28.K28R039.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134971 : Fin 149155) 80167
    Elkies28.K28R039.datum070.translatedRoot Elkies28.K28R039.datum071.translatedRoot Elkies28.K28R039.datum072.translatedRoot
    Elkies28.K28R039.datum070.exponent Elkies28.K28R039.datum071.exponent Elkies28.K28R039.datum072.exponent
    Elkies28.K28R039.datum070.root Elkies28.K28R039.datum071.root Elkies28.K28R039.datum072.root
    7887 7888 7889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum070 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum070 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum071 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum071 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum072 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum072 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134971) =
      [(7887, 2), (7888, 2), (7889, 2)])

/-- Fully split scalar CSR row 134972, above 80191. -/
theorem row_134972 : ordinaryPi (FullData.A.row (134972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80191) := ⟨Elkies28.K28R039.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134972 : Fin 149155) 80191
    Elkies28.K28R039.datum074.translatedRoot Elkies28.K28R039.datum075.translatedRoot Elkies28.K28R039.datum076.translatedRoot
    Elkies28.K28R039.datum074.exponent Elkies28.K28R039.datum075.exponent Elkies28.K28R039.datum076.exponent
    Elkies28.K28R039.datum074.root Elkies28.K28R039.datum075.root Elkies28.K28R039.datum076.root
    7891 7892 7893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum074 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum074 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum075 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum075 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum076 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum076 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134972) =
      [(7891, 2), (7892, 2), (7893, 2)])

/-- Fully split scalar CSR row 134973, above 80317. -/
theorem row_134973 : ordinaryPi (FullData.A.row (134973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80317) := ⟨Elkies28.K28R039.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134973 : Fin 149155) 80317
    Elkies28.K28R039.datum083.translatedRoot Elkies28.K28R039.datum084.translatedRoot Elkies28.K28R039.datum085.translatedRoot
    Elkies28.K28R039.datum083.exponent Elkies28.K28R039.datum084.exponent Elkies28.K28R039.datum085.exponent
    Elkies28.K28R039.datum083.root Elkies28.K28R039.datum084.root Elkies28.K28R039.datum085.root
    7900 7901 7902
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum083 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum083 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum084 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum084 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum085 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum085 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7902, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134973) =
      [(7900, 2), (7901, 2), (7902, 2)])

/-- Fully split scalar CSR row 134974, above 80341. -/
theorem row_134974 : ordinaryPi (FullData.A.row (134974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80341) := ⟨Elkies28.K28R039.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134974 : Fin 149155) 80341
    Elkies28.K28R039.datum087.translatedRoot Elkies28.K28R039.datum088.translatedRoot Elkies28.K28R039.datum089.translatedRoot
    Elkies28.K28R039.datum087.exponent Elkies28.K28R039.datum088.exponent Elkies28.K28R039.datum089.exponent
    Elkies28.K28R039.datum087.root Elkies28.K28R039.datum088.root Elkies28.K28R039.datum089.root
    7904 7905 7906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum087 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum087 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum088 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum088 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum089 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum089 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134974) =
      [(7904, 2), (7905, 2), (7906, 2)])

/-- Fully split scalar CSR row 134975, above 80369. -/
theorem row_134975 : ordinaryPi (FullData.A.row (134975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80369) := ⟨Elkies28.K28R039.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134975 : Fin 149155) 80369
    Elkies28.K28R039.datum092.translatedRoot Elkies28.K28R039.datum093.translatedRoot Elkies28.K28R039.datum094.translatedRoot
    Elkies28.K28R039.datum092.exponent Elkies28.K28R039.datum093.exponent Elkies28.K28R039.datum094.exponent
    Elkies28.K28R039.datum092.root Elkies28.K28R039.datum093.root Elkies28.K28R039.datum094.root
    7909 7910 7911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum092 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum092 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum093 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum093 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum094 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum094 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134975) =
      [(7909, 2), (7910, 2), (7911, 2)])

/-- Fully split scalar CSR row 134976, above 80447. -/
theorem row_134976 : ordinaryPi (FullData.A.row (134976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80447) := ⟨Elkies28.K28R039.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134976 : Fin 149155) 80447
    Elkies28.K28R039.datum098.translatedRoot Elkies28.K28R039.datum099.translatedRoot Elkies28.K28R039.datum100.translatedRoot
    Elkies28.K28R039.datum098.exponent Elkies28.K28R039.datum099.exponent Elkies28.K28R039.datum100.exponent
    Elkies28.K28R039.datum098.root Elkies28.K28R039.datum099.root Elkies28.K28R039.datum100.root
    7915 7916 7917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum098 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum098 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum099 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum099 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum100 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum100 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134976) =
      [(7915, 2), (7916, 2), (7917, 2)])

/-- Fully split scalar CSR row 134977, above 80489. -/
theorem row_134977 : ordinaryPi (FullData.A.row (134977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80489) := ⟨Elkies28.K28R039.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134977 : Fin 149155) 80489
    Elkies28.K28R039.datum101.translatedRoot Elkies28.K28R039.datum102.translatedRoot Elkies28.K28R039.datum103.translatedRoot
    Elkies28.K28R039.datum101.exponent Elkies28.K28R039.datum102.exponent Elkies28.K28R039.datum103.exponent
    Elkies28.K28R039.datum101.root Elkies28.K28R039.datum102.root Elkies28.K28R039.datum103.root
    7918 7919 7920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum101 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum101 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum102 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum102 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum103 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum103 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134977) =
      [(7918, 2), (7919, 2), (7920, 2)])

/-- Fully split scalar CSR row 134978, above 80513. -/
theorem row_134978 : ordinaryPi (FullData.A.row (134978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80513) := ⟨Elkies28.K28R039.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134978 : Fin 149155) 80513
    Elkies28.K28R039.datum105.translatedRoot Elkies28.K28R039.datum106.translatedRoot Elkies28.K28R039.datum107.translatedRoot
    Elkies28.K28R039.datum105.exponent Elkies28.K28R039.datum106.exponent Elkies28.K28R039.datum107.exponent
    Elkies28.K28R039.datum105.root Elkies28.K28R039.datum106.root Elkies28.K28R039.datum107.root
    7922 7923 7924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum105 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum105 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum106 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum106 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum107 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum107 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134978) =
      [(7922, 2), (7923, 2), (7924, 2)])

/-- Fully split scalar CSR row 134979, above 80557. -/
theorem row_134979 : ordinaryPi (FullData.A.row (134979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80557) := ⟨Elkies28.K28R039.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134979 : Fin 149155) 80557
    Elkies28.K28R039.datum109.translatedRoot Elkies28.K28R039.datum110.translatedRoot Elkies28.K28R039.datum111.translatedRoot
    Elkies28.K28R039.datum109.exponent Elkies28.K28R039.datum110.exponent Elkies28.K28R039.datum111.exponent
    Elkies28.K28R039.datum109.root Elkies28.K28R039.datum110.root Elkies28.K28R039.datum111.root
    7926 7927 7928
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum109 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum109 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum110 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum110 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum111 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum111 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7928, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134979) =
      [(7926, 2), (7927, 2), (7928, 2)])

/-- Fully split scalar CSR row 134980, above 80599. -/
theorem row_134980 : ordinaryPi (FullData.A.row (134980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80599) := ⟨Elkies28.K28R039.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134980 : Fin 149155) 80599
    Elkies28.K28R039.datum113.translatedRoot Elkies28.K28R039.datum114.translatedRoot Elkies28.K28R039.datum115.translatedRoot
    Elkies28.K28R039.datum113.exponent Elkies28.K28R039.datum114.exponent Elkies28.K28R039.datum115.exponent
    Elkies28.K28R039.datum113.root Elkies28.K28R039.datum114.root Elkies28.K28R039.datum115.root
    7930 7931 7932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum113 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum113 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum114 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum114 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum115 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum115 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134980) =
      [(7930, 2), (7931, 2), (7932, 2)])

/-- Fully split scalar CSR row 134981, above 80621. -/
theorem row_134981 : ordinaryPi (FullData.A.row (134981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80621) := ⟨Elkies28.K28R039.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134981 : Fin 149155) 80621
    Elkies28.K28R039.datum117.translatedRoot Elkies28.K28R039.datum118.translatedRoot Elkies28.K28R039.datum119.translatedRoot
    Elkies28.K28R039.datum117.exponent Elkies28.K28R039.datum118.exponent Elkies28.K28R039.datum119.exponent
    Elkies28.K28R039.datum117.root Elkies28.K28R039.datum118.root Elkies28.K28R039.datum119.root
    7934 7935 7936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum117 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum117 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum118 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum118 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum119 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum119 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134981) =
      [(7934, 2), (7935, 2), (7936, 2)])

/-- Fully split scalar CSR row 134982, above 80657. -/
theorem row_134982 : ordinaryPi (FullData.A.row (134982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80657) := ⟨Elkies28.K28R039.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134982 : Fin 149155) 80657
    Elkies28.K28R039.datum122.translatedRoot Elkies28.K28R039.datum123.translatedRoot Elkies28.K28R039.datum124.translatedRoot
    Elkies28.K28R039.datum122.exponent Elkies28.K28R039.datum123.exponent Elkies28.K28R039.datum124.exponent
    Elkies28.K28R039.datum122.root Elkies28.K28R039.datum123.root Elkies28.K28R039.datum124.root
    7939 7940 7941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum122 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum122 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum123 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum123 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum124 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum124 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134982) =
      [(7939, 2), (7940, 2), (7941, 2)])

/-- Fully split scalar CSR row 134983, above 80683. -/
theorem row_134983 : ordinaryPi (FullData.A.row (134983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80683) := ⟨Elkies28.K28R039.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134983 : Fin 149155) 80683
    Elkies28.K28R039.datum129.translatedRoot Elkies28.K28R039.datum130.translatedRoot Elkies28.K28R039.datum131.translatedRoot
    Elkies28.K28R039.datum129.exponent Elkies28.K28R039.datum130.exponent Elkies28.K28R039.datum131.exponent
    Elkies28.K28R039.datum129.root Elkies28.K28R039.datum130.root Elkies28.K28R039.datum131.root
    7946 7947 7948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum129 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum129 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum130 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum130 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum131 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum131 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134983) =
      [(7946, 2), (7947, 2), (7948, 2)])

/-- Fully split scalar CSR row 134984, above 80749. -/
theorem row_134984 : ordinaryPi (FullData.A.row (134984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80749) := ⟨Elkies28.K28R039.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134984 : Fin 149155) 80749
    Elkies28.K28R039.datum134.translatedRoot Elkies28.K28R039.datum135.translatedRoot Elkies28.K28R039.datum136.translatedRoot
    Elkies28.K28R039.datum134.exponent Elkies28.K28R039.datum135.exponent Elkies28.K28R039.datum136.exponent
    Elkies28.K28R039.datum134.root Elkies28.K28R039.datum135.root Elkies28.K28R039.datum136.root
    7951 7952 7953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum134 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum134 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum135 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum135 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum136 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum136 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134984) =
      [(7951, 2), (7952, 2), (7953, 2)])

/-- Fully split scalar CSR row 134985, above 80761. -/
theorem row_134985 : ordinaryPi (FullData.A.row (134985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80761) := ⟨Elkies28.K28R039.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134985 : Fin 149155) 80761
    Elkies28.K28R039.datum137.translatedRoot Elkies28.K28R039.datum138.translatedRoot Elkies28.K28R039.datum139.translatedRoot
    Elkies28.K28R039.datum137.exponent Elkies28.K28R039.datum138.exponent Elkies28.K28R039.datum139.exponent
    Elkies28.K28R039.datum137.root Elkies28.K28R039.datum138.root Elkies28.K28R039.datum139.root
    7954 7955 7956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum137 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum137 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum138 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum138 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum139 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum139 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134985) =
      [(7954, 2), (7955, 2), (7956, 2)])

/-- Fully split scalar CSR row 134986, above 80809. -/
theorem row_134986 : ordinaryPi (FullData.A.row (134986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80809) := ⟨Elkies28.K28R039.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134986 : Fin 149155) 80809
    Elkies28.K28R039.datum142.translatedRoot Elkies28.K28R039.datum143.translatedRoot Elkies28.K28R039.datum144.translatedRoot
    Elkies28.K28R039.datum142.exponent Elkies28.K28R039.datum143.exponent Elkies28.K28R039.datum144.exponent
    Elkies28.K28R039.datum142.root Elkies28.K28R039.datum143.root Elkies28.K28R039.datum144.root
    7959 7960 7961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum142 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum142 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum143 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum143 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum144 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum144 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134986) =
      [(7959, 2), (7960, 2), (7961, 2)])

/-- Fully split scalar CSR row 134987, above 80911. -/
theorem row_134987 : ordinaryPi (FullData.A.row (134987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80911) := ⟨Elkies28.K28R039.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134987 : Fin 149155) 80911
    Elkies28.K28R039.datum150.translatedRoot Elkies28.K28R039.datum151.translatedRoot Elkies28.K28R039.datum152.translatedRoot
    Elkies28.K28R039.datum150.exponent Elkies28.K28R039.datum151.exponent Elkies28.K28R039.datum152.exponent
    Elkies28.K28R039.datum150.root Elkies28.K28R039.datum151.root Elkies28.K28R039.datum152.root
    7967 7968 7969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum150 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum150 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum151 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum151 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum152 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum152 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134987) =
      [(7967, 2), (7968, 2), (7969, 2)])

/-- Fully split scalar CSR row 134988, above 80923. -/
theorem row_134988 : ordinaryPi (FullData.A.row (134988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80923) := ⟨Elkies28.K28R039.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134988 : Fin 149155) 80923
    Elkies28.K28R039.datum154.translatedRoot Elkies28.K28R039.datum155.translatedRoot Elkies28.K28R039.datum156.translatedRoot
    Elkies28.K28R039.datum154.exponent Elkies28.K28R039.datum155.exponent Elkies28.K28R039.datum156.exponent
    Elkies28.K28R039.datum154.root Elkies28.K28R039.datum155.root Elkies28.K28R039.datum156.root
    7971 7972 7973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum154 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum154 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum155 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum155 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum156 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum156 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134988) =
      [(7971, 2), (7972, 2), (7973, 2)])

/-- Fully split scalar CSR row 134989, above 80929. -/
theorem row_134989 : ordinaryPi (FullData.A.row (134989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80929) := ⟨Elkies28.K28R039.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134989 : Fin 149155) 80929
    Elkies28.K28R039.datum157.translatedRoot Elkies28.K28R039.datum158.translatedRoot Elkies28.K28R039.datum159.translatedRoot
    Elkies28.K28R039.datum157.exponent Elkies28.K28R039.datum158.exponent Elkies28.K28R039.datum159.exponent
    Elkies28.K28R039.datum157.root Elkies28.K28R039.datum158.root Elkies28.K28R039.datum159.root
    7974 7975 7976
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum157 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum157 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum158 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum158 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum159 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum159 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7976, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134989) =
      [(7974, 2), (7975, 2), (7976, 2)])

/-- Fully split scalar CSR row 134990, above 80933. -/
theorem row_134990 : ordinaryPi (FullData.A.row (134990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 80933) := ⟨Elkies28.K28R039.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134990 : Fin 149155) 80933
    Elkies28.K28R039.datum160.translatedRoot Elkies28.K28R039.datum161.translatedRoot Elkies28.K28R039.datum162.translatedRoot
    Elkies28.K28R039.datum160.exponent Elkies28.K28R039.datum161.exponent Elkies28.K28R039.datum162.exponent
    Elkies28.K28R039.datum160.root Elkies28.K28R039.datum161.root Elkies28.K28R039.datum162.root
    7977 7978 7979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum160 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum160 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum161 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum161 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum162 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum162 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134990) =
      [(7977, 2), (7978, 2), (7979, 2)])

/-- Fully split scalar CSR row 134991, above 81001. -/
theorem row_134991 : ordinaryPi (FullData.A.row (134991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 81001) := ⟨Elkies28.K28R039.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134991 : Fin 149155) 81001
    Elkies28.K28R039.datum165.translatedRoot Elkies28.K28R039.datum166.translatedRoot Elkies28.K28R039.datum167.translatedRoot
    Elkies28.K28R039.datum165.exponent Elkies28.K28R039.datum166.exponent Elkies28.K28R039.datum167.exponent
    Elkies28.K28R039.datum165.root Elkies28.K28R039.datum166.root Elkies28.K28R039.datum167.root
    7982 7983 7984
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum165 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum165 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum166 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum166 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum167 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum167 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7984, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134991) =
      [(7982, 2), (7983, 2), (7984, 2)])

/-- Fully split scalar CSR row 134992, above 81019. -/
theorem row_134992 : ordinaryPi (FullData.A.row (134992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 81019) := ⟨Elkies28.K28R039.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134992 : Fin 149155) 81019
    Elkies28.K28R039.datum170.translatedRoot Elkies28.K28R039.datum171.translatedRoot Elkies28.K28R039.datum172.translatedRoot
    Elkies28.K28R039.datum170.exponent Elkies28.K28R039.datum171.exponent Elkies28.K28R039.datum172.exponent
    Elkies28.K28R039.datum170.root Elkies28.K28R039.datum171.root Elkies28.K28R039.datum172.root
    7987 7988 7989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum170 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum170 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum171 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum171 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum172 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum172 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134992) =
      [(7987, 2), (7988, 2), (7989, 2)])

/-- Fully split scalar CSR row 134993, above 81041. -/
theorem row_134993 : ordinaryPi (FullData.A.row (134993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 81041) := ⟨Elkies28.K28R039.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134993 : Fin 149155) 81041
    Elkies28.K28R039.datum175.translatedRoot Elkies28.K28R039.datum176.translatedRoot Elkies28.K28R039.datum177.translatedRoot
    Elkies28.K28R039.datum175.exponent Elkies28.K28R039.datum176.exponent Elkies28.K28R039.datum177.exponent
    Elkies28.K28R039.datum175.root Elkies28.K28R039.datum176.root Elkies28.K28R039.datum177.root
    7992 7993 7994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum175 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum175 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum176 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum176 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum177 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum177 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134993) =
      [(7992, 2), (7993, 2), (7994, 2)])

/-- Fully split scalar CSR row 134994, above 81071. -/
theorem row_134994 : ordinaryPi (FullData.A.row (134994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 81071) := ⟨Elkies28.K28R039.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134994 : Fin 149155) 81071
    Elkies28.K28R039.datum181.translatedRoot Elkies28.K28R039.datum182.translatedRoot Elkies28.K28R039.datum183.translatedRoot
    Elkies28.K28R039.datum181.exponent Elkies28.K28R039.datum182.exponent Elkies28.K28R039.datum183.exponent
    Elkies28.K28R039.datum181.root Elkies28.K28R039.datum182.root Elkies28.K28R039.datum183.root
    7998 7999 8000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum181 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum181 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum182 ∈ Elkies28.K28C039.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum182 ∈ Elkies28.K28T00N004.rawData := by
        rw [Elkies28.K28T00N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨7999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum183 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum183 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134994) =
      [(7998, 2), (7999, 2), (8000, 2)])

/-- Fully split scalar CSR row 134995, above 81283. -/
theorem row_134995 : ordinaryPi (FullData.A.row (134995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 81283) := ⟨Elkies28.K28R039.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134995 : Fin 149155) 81283
    Elkies28.K28R039.datum195.translatedRoot Elkies28.K28R039.datum196.translatedRoot Elkies28.K28R039.datum197.translatedRoot
    Elkies28.K28R039.datum195.exponent Elkies28.K28R039.datum196.exponent Elkies28.K28R039.datum197.exponent
    Elkies28.K28R039.datum195.root Elkies28.K28R039.datum196.root Elkies28.K28R039.datum197.root
    8012 8013 8014
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum195 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum195 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum196 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum196 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum197 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum197 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R039.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8014, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134995) =
      [(8012, 2), (8013, 2), (8014, 2)])

/-- Fully split scalar CSR row 134996, above 81343. -/
theorem row_134996 : ordinaryPi (FullData.A.row (134996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 81343) := ⟨Elkies28.K28R040.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134996 : Fin 149155) 81343
    Elkies28.K28R040.datum000.translatedRoot Elkies28.K28R040.datum001.translatedRoot Elkies28.K28R040.datum002.translatedRoot
    Elkies28.K28R040.datum000.exponent Elkies28.K28R040.datum001.exponent Elkies28.K28R040.datum002.exponent
    Elkies28.K28R040.datum000.root Elkies28.K28R040.datum001.root Elkies28.K28R040.datum002.root
    8017 8018 8019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum000 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum000 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum001 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum001 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum002 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum002 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134996) =
      [(8017, 2), (8018, 2), (8019, 2)])

/-- Fully split scalar CSR row 134997, above 81509. -/
theorem row_134997 : ordinaryPi (FullData.A.row (134997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 81509) := ⟨Elkies28.K28R040.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134997 : Fin 149155) 81509
    Elkies28.K28R040.datum011.translatedRoot Elkies28.K28R040.datum012.translatedRoot Elkies28.K28R040.datum013.translatedRoot
    Elkies28.K28R040.datum011.exponent Elkies28.K28R040.datum012.exponent Elkies28.K28R040.datum013.exponent
    Elkies28.K28R040.datum011.root Elkies28.K28R040.datum012.root Elkies28.K28R040.datum013.root
    8028 8029 8030
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum011 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum011 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum012 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum012 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum013 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum013 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8030, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134997) =
      [(8028, 2), (8029, 2), (8030, 2)])

/-- Fully split scalar CSR row 134998, above 81533. -/
theorem row_134998 : ordinaryPi (FullData.A.row (134998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 81533) := ⟨Elkies28.K28R040.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134998 : Fin 149155) 81533
    Elkies28.K28R040.datum016.translatedRoot Elkies28.K28R040.datum017.translatedRoot Elkies28.K28R040.datum018.translatedRoot
    Elkies28.K28R040.datum016.exponent Elkies28.K28R040.datum017.exponent Elkies28.K28R040.datum018.exponent
    Elkies28.K28R040.datum016.root Elkies28.K28R040.datum017.root Elkies28.K28R040.datum018.root
    8033 8034 8035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum016 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum016 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum017 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum017 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum018 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum018 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134998) =
      [(8033, 2), (8034, 2), (8035, 2)])

/-- Fully split scalar CSR row 134999, above 81703. -/
theorem row_134999 : ordinaryPi (FullData.A.row (134999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 81703) := ⟨Elkies28.K28R040.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134999 : Fin 149155) 81703
    Elkies28.K28R040.datum026.translatedRoot Elkies28.K28R040.datum027.translatedRoot Elkies28.K28R040.datum028.translatedRoot
    Elkies28.K28R040.datum026.exponent Elkies28.K28R040.datum027.exponent Elkies28.K28R040.datum028.exponent
    Elkies28.K28R040.datum026.root Elkies28.K28R040.datum027.root Elkies28.K28R040.datum028.root
    8043 8044 8045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum026 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum026 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum027 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum027 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum028 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum028 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134999) =
      [(8043, 2), (8044, 2), (8045, 2)])

/-- Fully split scalar CSR row 135000, above 81899. -/
theorem row_135000 : ordinaryPi (FullData.A.row (135000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 81899) := ⟨Elkies28.K28R040.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135000 : Fin 149155) 81899
    Elkies28.K28R040.datum033.translatedRoot Elkies28.K28R040.datum034.translatedRoot Elkies28.K28R040.datum035.translatedRoot
    Elkies28.K28R040.datum033.exponent Elkies28.K28R040.datum034.exponent Elkies28.K28R040.datum035.exponent
    Elkies28.K28R040.datum033.root Elkies28.K28R040.datum034.root Elkies28.K28R040.datum035.root
    8050 8051 8052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum033 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum033 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum034 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum034 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum035 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum035 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135000) =
      [(8050, 2), (8051, 2), (8052, 2)])

/-- Fully split scalar CSR row 135001, above 81931. -/
theorem row_135001 : ordinaryPi (FullData.A.row (135001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 81931) := ⟨Elkies28.K28R040.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135001 : Fin 149155) 81931
    Elkies28.K28R040.datum038.translatedRoot Elkies28.K28R040.datum039.translatedRoot Elkies28.K28R040.datum040.translatedRoot
    Elkies28.K28R040.datum038.exponent Elkies28.K28R040.datum039.exponent Elkies28.K28R040.datum040.exponent
    Elkies28.K28R040.datum038.root Elkies28.K28R040.datum039.root Elkies28.K28R040.datum040.root
    8055 8056 8057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum038 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum038 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum039 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum039 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum040 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum040 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135001) =
      [(8055, 2), (8056, 2), (8057, 2)])

/-- Fully split scalar CSR row 135002, above 81953. -/
theorem row_135002 : ordinaryPi (FullData.A.row (135002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 81953) := ⟨Elkies28.K28R040.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135002 : Fin 149155) 81953
    Elkies28.K28R040.datum043.translatedRoot Elkies28.K28R040.datum044.translatedRoot Elkies28.K28R040.datum045.translatedRoot
    Elkies28.K28R040.datum043.exponent Elkies28.K28R040.datum044.exponent Elkies28.K28R040.datum045.exponent
    Elkies28.K28R040.datum043.root Elkies28.K28R040.datum044.root Elkies28.K28R040.datum045.root
    8060 8061 8062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum043 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum043 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum044 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum044 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum045 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum045 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135002) =
      [(8060, 2), (8061, 2), (8062, 2)])

/-- Fully split scalar CSR row 135003, above 81973. -/
theorem row_135003 : ordinaryPi (FullData.A.row (135003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 81973) := ⟨Elkies28.K28R040.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135003 : Fin 149155) 81973
    Elkies28.K28R040.datum047.translatedRoot Elkies28.K28R040.datum048.translatedRoot Elkies28.K28R040.datum049.translatedRoot
    Elkies28.K28R040.datum047.exponent Elkies28.K28R040.datum048.exponent Elkies28.K28R040.datum049.exponent
    Elkies28.K28R040.datum047.root Elkies28.K28R040.datum048.root Elkies28.K28R040.datum049.root
    8064 8065 8066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum047 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum047 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum048 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum048 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum049 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum049 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135003) =
      [(8064, 2), (8065, 2), (8066, 2)])

/-- Fully split scalar CSR row 135004, above 82007. -/
theorem row_135004 : ordinaryPi (FullData.A.row (135004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 82007) := ⟨Elkies28.K28R040.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135004 : Fin 149155) 82007
    Elkies28.K28R040.datum050.translatedRoot Elkies28.K28R040.datum051.translatedRoot Elkies28.K28R040.datum052.translatedRoot
    Elkies28.K28R040.datum050.exponent Elkies28.K28R040.datum051.exponent Elkies28.K28R040.datum052.exponent
    Elkies28.K28R040.datum050.root Elkies28.K28R040.datum051.root Elkies28.K28R040.datum052.root
    8067 8068 8069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum050 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum050 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum051 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum051 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum052 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum052 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135004) =
      [(8067, 2), (8068, 2), (8069, 2)])

/-- Fully split scalar CSR row 135005, above 82009. -/
theorem row_135005 : ordinaryPi (FullData.A.row (135005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 82009) := ⟨Elkies28.K28R040.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135005 : Fin 149155) 82009
    Elkies28.K28R040.datum053.translatedRoot Elkies28.K28R040.datum054.translatedRoot Elkies28.K28R040.datum055.translatedRoot
    Elkies28.K28R040.datum053.exponent Elkies28.K28R040.datum054.exponent Elkies28.K28R040.datum055.exponent
    Elkies28.K28R040.datum053.root Elkies28.K28R040.datum054.root Elkies28.K28R040.datum055.root
    8070 8071 8072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum053 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum053 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum054 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum054 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum055 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum055 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135005) =
      [(8070, 2), (8071, 2), (8072, 2)])

/-- Fully split scalar CSR row 135006, above 82129. -/
theorem row_135006 : ordinaryPi (FullData.A.row (135006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 82129) := ⟨Elkies28.K28R040.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135006 : Fin 149155) 82129
    Elkies28.K28R040.datum058.translatedRoot Elkies28.K28R040.datum059.translatedRoot Elkies28.K28R040.datum060.translatedRoot
    Elkies28.K28R040.datum058.exponent Elkies28.K28R040.datum059.exponent Elkies28.K28R040.datum060.exponent
    Elkies28.K28R040.datum058.root Elkies28.K28R040.datum059.root Elkies28.K28R040.datum060.root
    8075 8076 8077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum058 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum058 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum059 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum059 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum060 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum060 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135006) =
      [(8075, 2), (8076, 2), (8077, 2)])

/-- Fully split scalar CSR row 135007, above 82139. -/
theorem row_135007 : ordinaryPi (FullData.A.row (135007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 82139) := ⟨Elkies28.K28R040.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135007 : Fin 149155) 82139
    Elkies28.K28R040.datum061.translatedRoot Elkies28.K28R040.datum062.translatedRoot Elkies28.K28R040.datum063.translatedRoot
    Elkies28.K28R040.datum061.exponent Elkies28.K28R040.datum062.exponent Elkies28.K28R040.datum063.exponent
    Elkies28.K28R040.datum061.root Elkies28.K28R040.datum062.root Elkies28.K28R040.datum063.root
    8078 8079 8080
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum061 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum061 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum062 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum062 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum063 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum063 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8080, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135007) =
      [(8078, 2), (8079, 2), (8080, 2)])

/-- Fully split scalar CSR row 135008, above 82189. -/
theorem row_135008 : ordinaryPi (FullData.A.row (135008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 82189) := ⟨Elkies28.K28R040.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135008 : Fin 149155) 82189
    Elkies28.K28R040.datum066.translatedRoot Elkies28.K28R040.datum067.translatedRoot Elkies28.K28R040.datum068.translatedRoot
    Elkies28.K28R040.datum066.exponent Elkies28.K28R040.datum067.exponent Elkies28.K28R040.datum068.exponent
    Elkies28.K28R040.datum066.root Elkies28.K28R040.datum067.root Elkies28.K28R040.datum068.root
    8083 8084 8085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum066 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum066 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum067 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum067 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum068 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum068 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135008) =
      [(8083, 2), (8084, 2), (8085, 2)])

/-- Fully split scalar CSR row 135009, above 82549. -/
theorem row_135009 : ordinaryPi (FullData.A.row (135009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 82549) := ⟨Elkies28.K28R040.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135009 : Fin 149155) 82549
    Elkies28.K28R040.datum087.translatedRoot Elkies28.K28R040.datum088.translatedRoot Elkies28.K28R040.datum089.translatedRoot
    Elkies28.K28R040.datum087.exponent Elkies28.K28R040.datum088.exponent Elkies28.K28R040.datum089.exponent
    Elkies28.K28R040.datum087.root Elkies28.K28R040.datum088.root Elkies28.K28R040.datum089.root
    8104 8105 8106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum087 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum087 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum088 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum088 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum089 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum089 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135009) =
      [(8104, 2), (8105, 2), (8106, 2)])

/-- Fully split scalar CSR row 135010, above 82699. -/
theorem row_135010 : ordinaryPi (FullData.A.row (135010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 82699) := ⟨Elkies28.K28R040.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135010 : Fin 149155) 82699
    Elkies28.K28R040.datum096.translatedRoot Elkies28.K28R040.datum097.translatedRoot Elkies28.K28R040.datum098.translatedRoot
    Elkies28.K28R040.datum096.exponent Elkies28.K28R040.datum097.exponent Elkies28.K28R040.datum098.exponent
    Elkies28.K28R040.datum096.root Elkies28.K28R040.datum097.root Elkies28.K28R040.datum098.root
    8113 8114 8115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum096 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum096 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum097 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum097 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum098 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum098 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135010) =
      [(8113, 2), (8114, 2), (8115, 2)])

/-- Fully split scalar CSR row 135011, above 82723. -/
theorem row_135011 : ordinaryPi (FullData.A.row (135011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 82723) := ⟨Elkies28.K28R040.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135011 : Fin 149155) 82723
    Elkies28.K28R040.datum100.translatedRoot Elkies28.K28R040.datum101.translatedRoot Elkies28.K28R040.datum102.translatedRoot
    Elkies28.K28R040.datum100.exponent Elkies28.K28R040.datum101.exponent Elkies28.K28R040.datum102.exponent
    Elkies28.K28R040.datum100.root Elkies28.K28R040.datum101.root Elkies28.K28R040.datum102.root
    8117 8118 8119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum100 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum100 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum101 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum101 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum102 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum102 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum102 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135011) =
      [(8117, 2), (8118, 2), (8119, 2)])

/-- Fully split scalar CSR row 135012, above 82781. -/
theorem row_135012 : ordinaryPi (FullData.A.row (135012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 82781) := ⟨Elkies28.K28R040.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135012 : Fin 149155) 82781
    Elkies28.K28R040.datum106.translatedRoot Elkies28.K28R040.datum107.translatedRoot Elkies28.K28R040.datum108.translatedRoot
    Elkies28.K28R040.datum106.exponent Elkies28.K28R040.datum107.exponent Elkies28.K28R040.datum108.exponent
    Elkies28.K28R040.datum106.root Elkies28.K28R040.datum107.root Elkies28.K28R040.datum108.root
    8123 8124 8125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum106 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum106 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum107 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum107 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum108 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum108 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135012) =
      [(8123, 2), (8124, 2), (8125, 2)])

/-- Fully split scalar CSR row 135013, above 82793. -/
theorem row_135013 : ordinaryPi (FullData.A.row (135013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 82793) := ⟨Elkies28.K28R040.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135013 : Fin 149155) 82793
    Elkies28.K28R040.datum109.translatedRoot Elkies28.K28R040.datum110.translatedRoot Elkies28.K28R040.datum111.translatedRoot
    Elkies28.K28R040.datum109.exponent Elkies28.K28R040.datum110.exponent Elkies28.K28R040.datum111.exponent
    Elkies28.K28R040.datum109.root Elkies28.K28R040.datum110.root Elkies28.K28R040.datum111.root
    8126 8127 8128
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum109 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum109 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum110 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum110 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum111 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum111 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8128, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135013) =
      [(8126, 2), (8127, 2), (8128, 2)])

/-- Fully split scalar CSR row 135014, above 82913. -/
theorem row_135014 : ordinaryPi (FullData.A.row (135014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 82913) := ⟨Elkies28.K28R040.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135014 : Fin 149155) 82913
    Elkies28.K28R040.datum115.translatedRoot Elkies28.K28R040.datum116.translatedRoot Elkies28.K28R040.datum117.translatedRoot
    Elkies28.K28R040.datum115.exponent Elkies28.K28R040.datum116.exponent Elkies28.K28R040.datum117.exponent
    Elkies28.K28R040.datum115.root Elkies28.K28R040.datum116.root Elkies28.K28R040.datum117.root
    8132 8133 8134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum115 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum115 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum116 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum116 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum117 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum117 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135014) =
      [(8132, 2), (8133, 2), (8134, 2)])

/-- Fully split scalar CSR row 135015, above 82997. -/
theorem row_135015 : ordinaryPi (FullData.A.row (135015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 82997) := ⟨Elkies28.K28R040.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135015 : Fin 149155) 82997
    Elkies28.K28R040.datum120.translatedRoot Elkies28.K28R040.datum121.translatedRoot Elkies28.K28R040.datum122.translatedRoot
    Elkies28.K28R040.datum120.exponent Elkies28.K28R040.datum121.exponent Elkies28.K28R040.datum122.exponent
    Elkies28.K28R040.datum120.root Elkies28.K28R040.datum121.root Elkies28.K28R040.datum122.root
    8137 8138 8139
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum120 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum120 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum121 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum121 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum122 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum122 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8139, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135015) =
      [(8137, 2), (8138, 2), (8139, 2)])

/-- Fully split scalar CSR row 135016, above 83077. -/
theorem row_135016 : ordinaryPi (FullData.A.row (135016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 83077) := ⟨Elkies28.K28R040.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135016 : Fin 149155) 83077
    Elkies28.K28R040.datum128.translatedRoot Elkies28.K28R040.datum129.translatedRoot Elkies28.K28R040.datum130.translatedRoot
    Elkies28.K28R040.datum128.exponent Elkies28.K28R040.datum129.exponent Elkies28.K28R040.datum130.exponent
    Elkies28.K28R040.datum128.root Elkies28.K28R040.datum129.root Elkies28.K28R040.datum130.root
    8145 8146 8147
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum128 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum128 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum129 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum129 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum130 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum130 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8147, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135016) =
      [(8145, 2), (8146, 2), (8147, 2)])

/-- Fully split scalar CSR row 135017, above 83357. -/
theorem row_135017 : ordinaryPi (FullData.A.row (135017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 83357) := ⟨Elkies28.K28R040.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135017 : Fin 149155) 83357
    Elkies28.K28R040.datum143.translatedRoot Elkies28.K28R040.datum144.translatedRoot Elkies28.K28R040.datum145.translatedRoot
    Elkies28.K28R040.datum143.exponent Elkies28.K28R040.datum144.exponent Elkies28.K28R040.datum145.exponent
    Elkies28.K28R040.datum143.root Elkies28.K28R040.datum144.root Elkies28.K28R040.datum145.root
    8160 8161 8162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum143 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum143 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum144 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum144 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum145 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum145 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135017) =
      [(8160, 2), (8161, 2), (8162, 2)])

/-- Fully split scalar CSR row 135018, above 83431. -/
theorem row_135018 : ordinaryPi (FullData.A.row (135018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 83431) := ⟨Elkies28.K28R040.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135018 : Fin 149155) 83431
    Elkies28.K28R040.datum150.translatedRoot Elkies28.K28R040.datum151.translatedRoot Elkies28.K28R040.datum152.translatedRoot
    Elkies28.K28R040.datum150.exponent Elkies28.K28R040.datum151.exponent Elkies28.K28R040.datum152.exponent
    Elkies28.K28R040.datum150.root Elkies28.K28R040.datum151.root Elkies28.K28R040.datum152.root
    8167 8168 8169
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum150 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum150 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum151 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum151 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum152 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum152 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8169, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135018) =
      [(8167, 2), (8168, 2), (8169, 2)])

/-- Fully split scalar CSR row 135019, above 83437. -/
theorem row_135019 : ordinaryPi (FullData.A.row (135019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 83437) := ⟨Elkies28.K28R040.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135019 : Fin 149155) 83437
    Elkies28.K28R040.datum153.translatedRoot Elkies28.K28R040.datum154.translatedRoot Elkies28.K28R040.datum155.translatedRoot
    Elkies28.K28R040.datum153.exponent Elkies28.K28R040.datum154.exponent Elkies28.K28R040.datum155.exponent
    Elkies28.K28R040.datum153.root Elkies28.K28R040.datum154.root Elkies28.K28R040.datum155.root
    8170 8171 8172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum153 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum153 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum154 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum154 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum154 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum155 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum155 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135019) =
      [(8170, 2), (8171, 2), (8172, 2)])

/-- Fully split scalar CSR row 135020, above 83449. -/
theorem row_135020 : ordinaryPi (FullData.A.row (135020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 83449) := ⟨Elkies28.K28R040.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135020 : Fin 149155) 83449
    Elkies28.K28R040.datum156.translatedRoot Elkies28.K28R040.datum157.translatedRoot Elkies28.K28R040.datum158.translatedRoot
    Elkies28.K28R040.datum156.exponent Elkies28.K28R040.datum157.exponent Elkies28.K28R040.datum158.exponent
    Elkies28.K28R040.datum156.root Elkies28.K28R040.datum157.root Elkies28.K28R040.datum158.root
    8173 8174 8175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum156 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum156 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum157 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum157 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum158 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum158 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135020) =
      [(8173, 2), (8174, 2), (8175, 2)])

/-- Fully split scalar CSR row 135021, above 83563. -/
theorem row_135021 : ordinaryPi (FullData.A.row (135021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 83563) := ⟨Elkies28.K28R040.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135021 : Fin 149155) 83563
    Elkies28.K28R040.datum164.translatedRoot Elkies28.K28R040.datum165.translatedRoot Elkies28.K28R040.datum166.translatedRoot
    Elkies28.K28R040.datum164.exponent Elkies28.K28R040.datum165.exponent Elkies28.K28R040.datum166.exponent
    Elkies28.K28R040.datum164.root Elkies28.K28R040.datum165.root Elkies28.K28R040.datum166.root
    8181 8182 8183
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum164 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum164 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum165 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum165 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum166 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum166 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8183, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135021) =
      [(8181, 2), (8182, 2), (8183, 2)])

/-- Fully split scalar CSR row 135022, above 83617. -/
theorem row_135022 : ordinaryPi (FullData.A.row (135022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 83617) := ⟨Elkies28.K28R040.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135022 : Fin 149155) 83617
    Elkies28.K28R040.datum170.translatedRoot Elkies28.K28R040.datum171.translatedRoot Elkies28.K28R040.datum172.translatedRoot
    Elkies28.K28R040.datum170.exponent Elkies28.K28R040.datum171.exponent Elkies28.K28R040.datum172.exponent
    Elkies28.K28R040.datum170.root Elkies28.K28R040.datum171.root Elkies28.K28R040.datum172.root
    8187 8188 8189
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum170 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum170 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum171 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum171 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum172 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum172 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8189, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135022) =
      [(8187, 2), (8188, 2), (8189, 2)])

/-- Fully split scalar CSR row 135023, above 83639. -/
theorem row_135023 : ordinaryPi (FullData.A.row (135023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 83639) := ⟨Elkies28.K28R040.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135023 : Fin 149155) 83639
    Elkies28.K28R040.datum174.translatedRoot Elkies28.K28R040.datum175.translatedRoot Elkies28.K28R040.datum176.translatedRoot
    Elkies28.K28R040.datum174.exponent Elkies28.K28R040.datum175.exponent Elkies28.K28R040.datum176.exponent
    Elkies28.K28R040.datum174.root Elkies28.K28R040.datum175.root Elkies28.K28R040.datum176.root
    8191 8192 8193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum174 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum174 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum175 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum175 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum176 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum176 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135023) =
      [(8191, 2), (8192, 2), (8193, 2)])

/-- Fully split scalar CSR row 135024, above 83717. -/
theorem row_135024 : ordinaryPi (FullData.A.row (135024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 83717) := ⟨Elkies28.K28R040.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135024 : Fin 149155) 83717
    Elkies28.K28R040.datum181.translatedRoot Elkies28.K28R040.datum182.translatedRoot Elkies28.K28R040.datum183.translatedRoot
    Elkies28.K28R040.datum181.exponent Elkies28.K28R040.datum182.exponent Elkies28.K28R040.datum183.exponent
    Elkies28.K28R040.datum181.root Elkies28.K28R040.datum182.root Elkies28.K28R040.datum183.root
    8198 8199 8200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum181 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum181 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum182 ∈ Elkies28.K28C040.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum182 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum183 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum183 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135024) =
      [(8198, 2), (8199, 2), (8200, 2)])

/-- Fully split scalar CSR row 135025, above 83833. -/
theorem row_135025 : ordinaryPi (FullData.A.row (135025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 83833) := ⟨Elkies28.K28R040.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135025 : Fin 149155) 83833
    Elkies28.K28R040.datum185.translatedRoot Elkies28.K28R040.datum186.translatedRoot Elkies28.K28R040.datum187.translatedRoot
    Elkies28.K28R040.datum185.exponent Elkies28.K28R040.datum186.exponent Elkies28.K28R040.datum187.exponent
    Elkies28.K28R040.datum185.root Elkies28.K28R040.datum186.root Elkies28.K28R040.datum187.root
    8202 8203 8204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum185 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum185 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum186 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum186 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum187 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum187 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135025) =
      [(8202, 2), (8203, 2), (8204, 2)])

/-- Fully split scalar CSR row 135026, above 83869. -/
theorem row_135026 : ordinaryPi (FullData.A.row (135026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 83869) := ⟨Elkies28.K28R040.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135026 : Fin 149155) 83869
    Elkies28.K28R040.datum190.translatedRoot Elkies28.K28R040.datum191.translatedRoot Elkies28.K28R040.datum192.translatedRoot
    Elkies28.K28R040.datum190.exponent Elkies28.K28R040.datum191.exponent Elkies28.K28R040.datum192.exponent
    Elkies28.K28R040.datum190.root Elkies28.K28R040.datum191.root Elkies28.K28R040.datum192.root
    8207 8208 8209
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum190 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum190 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum191 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum191 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum192 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum192 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8209, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135026) =
      [(8207, 2), (8208, 2), (8209, 2)])

/-- Fully split scalar CSR row 135027, above 83969. -/
theorem row_135027 : ordinaryPi (FullData.A.row (135027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 83969) := ⟨Elkies28.K28R040.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135027 : Fin 149155) 83969
    Elkies28.K28R040.datum197.translatedRoot Elkies28.K28R040.datum198.translatedRoot Elkies28.K28R040.datum199.translatedRoot
    Elkies28.K28R040.datum197.exponent Elkies28.K28R040.datum198.exponent Elkies28.K28R040.datum199.exponent
    Elkies28.K28R040.datum197.root Elkies28.K28R040.datum198.root Elkies28.K28R040.datum199.root
    8214 8215 8216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum197 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum197 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum198 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum198 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum199 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum199 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135027) =
      [(8214, 2), (8215, 2), (8216, 2)])

/-- Fully split scalar CSR row 135028, above 83983. -/
theorem row_135028 : ordinaryPi (FullData.A.row (135028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 83983) := ⟨Elkies28.K28R041.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135028 : Fin 149155) 83983
    Elkies28.K28R041.datum000.translatedRoot Elkies28.K28R041.datum001.translatedRoot Elkies28.K28R041.datum002.translatedRoot
    Elkies28.K28R041.datum000.exponent Elkies28.K28R041.datum001.exponent Elkies28.K28R041.datum002.exponent
    Elkies28.K28R041.datum000.root Elkies28.K28R041.datum001.root Elkies28.K28R041.datum002.root
    8217 8218 8219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum000 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum000 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum001 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum001 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum002 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum002 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135028) =
      [(8217, 2), (8218, 2), (8219, 2)])

/-- Fully split scalar CSR row 135029, above 84121. -/
theorem row_135029 : ordinaryPi (FullData.A.row (135029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84121) := ⟨Elkies28.K28R041.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135029 : Fin 149155) 84121
    Elkies28.K28R041.datum005.translatedRoot Elkies28.K28R041.datum006.translatedRoot Elkies28.K28R041.datum007.translatedRoot
    Elkies28.K28R041.datum005.exponent Elkies28.K28R041.datum006.exponent Elkies28.K28R041.datum007.exponent
    Elkies28.K28R041.datum005.root Elkies28.K28R041.datum006.root Elkies28.K28R041.datum007.root
    8222 8223 8224
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum005 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum005 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum006 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum006 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum007 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum007 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8224, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135029) =
      [(8222, 2), (8223, 2), (8224, 2)])

/-- Fully split scalar CSR row 135030, above 84163. -/
theorem row_135030 : ordinaryPi (FullData.A.row (135030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84163) := ⟨Elkies28.K28R041.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135030 : Fin 149155) 84163
    Elkies28.K28R041.datum009.translatedRoot Elkies28.K28R041.datum010.translatedRoot Elkies28.K28R041.datum011.translatedRoot
    Elkies28.K28R041.datum009.exponent Elkies28.K28R041.datum010.exponent Elkies28.K28R041.datum011.exponent
    Elkies28.K28R041.datum009.root Elkies28.K28R041.datum010.root Elkies28.K28R041.datum011.root
    8226 8227 8228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum009 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum009 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum010 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum010 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum011 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum011 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135030) =
      [(8226, 2), (8227, 2), (8228, 2)])

/-- Fully split scalar CSR row 135031, above 84179. -/
theorem row_135031 : ordinaryPi (FullData.A.row (135031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84179) := ⟨Elkies28.K28R041.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135031 : Fin 149155) 84179
    Elkies28.K28R041.datum012.translatedRoot Elkies28.K28R041.datum013.translatedRoot Elkies28.K28R041.datum014.translatedRoot
    Elkies28.K28R041.datum012.exponent Elkies28.K28R041.datum013.exponent Elkies28.K28R041.datum014.exponent
    Elkies28.K28R041.datum012.root Elkies28.K28R041.datum013.root Elkies28.K28R041.datum014.root
    8229 8230 8231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum012 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum012 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum013 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum013 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum014 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum014 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135031) =
      [(8229, 2), (8230, 2), (8231, 2)])

/-- Fully split scalar CSR row 135032, above 84223. -/
theorem row_135032 : ordinaryPi (FullData.A.row (135032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84223) := ⟨Elkies28.K28R041.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135032 : Fin 149155) 84223
    Elkies28.K28R041.datum016.translatedRoot Elkies28.K28R041.datum017.translatedRoot Elkies28.K28R041.datum018.translatedRoot
    Elkies28.K28R041.datum016.exponent Elkies28.K28R041.datum017.exponent Elkies28.K28R041.datum018.exponent
    Elkies28.K28R041.datum016.root Elkies28.K28R041.datum017.root Elkies28.K28R041.datum018.root
    8233 8234 8235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum016 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum016 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum017 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum017 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum018 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum018 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135032) =
      [(8233, 2), (8234, 2), (8235, 2)])

/-- Fully split scalar CSR row 135033, above 84299. -/
theorem row_135033 : ordinaryPi (FullData.A.row (135033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84299) := ⟨Elkies28.K28R041.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135033 : Fin 149155) 84299
    Elkies28.K28R041.datum020.translatedRoot Elkies28.K28R041.datum021.translatedRoot Elkies28.K28R041.datum022.translatedRoot
    Elkies28.K28R041.datum020.exponent Elkies28.K28R041.datum021.exponent Elkies28.K28R041.datum022.exponent
    Elkies28.K28R041.datum020.root Elkies28.K28R041.datum021.root Elkies28.K28R041.datum022.root
    8237 8238 8239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum020 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum020 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum021 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum021 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum022 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum022 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135033) =
      [(8237, 2), (8238, 2), (8239, 2)])

/-- Fully split scalar CSR row 135034, above 84313. -/
theorem row_135034 : ordinaryPi (FullData.A.row (135034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84313) := ⟨Elkies28.K28R041.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135034 : Fin 149155) 84313
    Elkies28.K28R041.datum023.translatedRoot Elkies28.K28R041.datum024.translatedRoot Elkies28.K28R041.datum025.translatedRoot
    Elkies28.K28R041.datum023.exponent Elkies28.K28R041.datum024.exponent Elkies28.K28R041.datum025.exponent
    Elkies28.K28R041.datum023.root Elkies28.K28R041.datum024.root Elkies28.K28R041.datum025.root
    8240 8241 8242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum023 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum023 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum024 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum024 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum025 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum025 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135034) =
      [(8240, 2), (8241, 2), (8242, 2)])

/-- Fully split scalar CSR row 135035, above 84401. -/
theorem row_135035 : ordinaryPi (FullData.A.row (135035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84401) := ⟨Elkies28.K28R041.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135035 : Fin 149155) 84401
    Elkies28.K28R041.datum031.translatedRoot Elkies28.K28R041.datum032.translatedRoot Elkies28.K28R041.datum033.translatedRoot
    Elkies28.K28R041.datum031.exponent Elkies28.K28R041.datum032.exponent Elkies28.K28R041.datum033.exponent
    Elkies28.K28R041.datum031.root Elkies28.K28R041.datum032.root Elkies28.K28R041.datum033.root
    8248 8249 8250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum031 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum031 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum032 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum032 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum033 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum033 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135035) =
      [(8248, 2), (8249, 2), (8250, 2)])

/-- Fully split scalar CSR row 135036, above 84437. -/
theorem row_135036 : ordinaryPi (FullData.A.row (135036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84437) := ⟨Elkies28.K28R041.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135036 : Fin 149155) 84437
    Elkies28.K28R041.datum035.translatedRoot Elkies28.K28R041.datum036.translatedRoot Elkies28.K28R041.datum037.translatedRoot
    Elkies28.K28R041.datum035.exponent Elkies28.K28R041.datum036.exponent Elkies28.K28R041.datum037.exponent
    Elkies28.K28R041.datum035.root Elkies28.K28R041.datum036.root Elkies28.K28R041.datum037.root
    8252 8253 8254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum035 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum035 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum036 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum036 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum037 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum037 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135036) =
      [(8252, 2), (8253, 2), (8254, 2)])

/-- Fully split scalar CSR row 135037, above 84467. -/
theorem row_135037 : ordinaryPi (FullData.A.row (135037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84467) := ⟨Elkies28.K28R041.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135037 : Fin 149155) 84467
    Elkies28.K28R041.datum041.translatedRoot Elkies28.K28R041.datum042.translatedRoot Elkies28.K28R041.datum043.translatedRoot
    Elkies28.K28R041.datum041.exponent Elkies28.K28R041.datum042.exponent Elkies28.K28R041.datum043.exponent
    Elkies28.K28R041.datum041.root Elkies28.K28R041.datum042.root Elkies28.K28R041.datum043.root
    8258 8259 8260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum041 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum041 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum042 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum042 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum043 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum043 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135037) =
      [(8258, 2), (8259, 2), (8260, 2)])

/-- Fully split scalar CSR row 135038, above 84589. -/
theorem row_135038 : ordinaryPi (FullData.A.row (135038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84589) := ⟨Elkies28.K28R041.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135038 : Fin 149155) 84589
    Elkies28.K28R041.datum050.translatedRoot Elkies28.K28R041.datum051.translatedRoot Elkies28.K28R041.datum052.translatedRoot
    Elkies28.K28R041.datum050.exponent Elkies28.K28R041.datum051.exponent Elkies28.K28R041.datum052.exponent
    Elkies28.K28R041.datum050.root Elkies28.K28R041.datum051.root Elkies28.K28R041.datum052.root
    8267 8268 8269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum050 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum050 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum051 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum051 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum052 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum052 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135038) =
      [(8267, 2), (8268, 2), (8269, 2)])

/-- Fully split scalar CSR row 135039, above 84719. -/
theorem row_135039 : ordinaryPi (FullData.A.row (135039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84719) := ⟨Elkies28.K28R041.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135039 : Fin 149155) 84719
    Elkies28.K28R041.datum059.translatedRoot Elkies28.K28R041.datum060.translatedRoot Elkies28.K28R041.datum061.translatedRoot
    Elkies28.K28R041.datum059.exponent Elkies28.K28R041.datum060.exponent Elkies28.K28R041.datum061.exponent
    Elkies28.K28R041.datum059.root Elkies28.K28R041.datum060.root Elkies28.K28R041.datum061.root
    8276 8277 8278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum059 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum059 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum060 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum060 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum061 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum061 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135039) =
      [(8276, 2), (8277, 2), (8278, 2)])

/-- Fully split scalar CSR row 135040, above 84731. -/
theorem row_135040 : ordinaryPi (FullData.A.row (135040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84731) := ⟨Elkies28.K28R041.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135040 : Fin 149155) 84731
    Elkies28.K28R041.datum062.translatedRoot Elkies28.K28R041.datum063.translatedRoot Elkies28.K28R041.datum064.translatedRoot
    Elkies28.K28R041.datum062.exponent Elkies28.K28R041.datum063.exponent Elkies28.K28R041.datum064.exponent
    Elkies28.K28R041.datum062.root Elkies28.K28R041.datum063.root Elkies28.K28R041.datum064.root
    8279 8280 8281
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum062 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum062 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum063 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum063 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum064 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum064 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8281, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135040) =
      [(8279, 2), (8280, 2), (8281, 2)])

/-- Fully split scalar CSR row 135041, above 84737. -/
theorem row_135041 : ordinaryPi (FullData.A.row (135041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84737) := ⟨Elkies28.K28R041.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135041 : Fin 149155) 84737
    Elkies28.K28R041.datum065.translatedRoot Elkies28.K28R041.datum066.translatedRoot Elkies28.K28R041.datum067.translatedRoot
    Elkies28.K28R041.datum065.exponent Elkies28.K28R041.datum066.exponent Elkies28.K28R041.datum067.exponent
    Elkies28.K28R041.datum065.root Elkies28.K28R041.datum066.root Elkies28.K28R041.datum067.root
    8282 8283 8284
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum065 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum065 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum066 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum066 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum067 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum067 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8284, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135041) =
      [(8282, 2), (8283, 2), (8284, 2)])

/-- Fully split scalar CSR row 135042, above 84787. -/
theorem row_135042 : ordinaryPi (FullData.A.row (135042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84787) := ⟨Elkies28.K28R041.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135042 : Fin 149155) 84787
    Elkies28.K28R041.datum069.translatedRoot Elkies28.K28R041.datum070.translatedRoot Elkies28.K28R041.datum071.translatedRoot
    Elkies28.K28R041.datum069.exponent Elkies28.K28R041.datum070.exponent Elkies28.K28R041.datum071.exponent
    Elkies28.K28R041.datum069.root Elkies28.K28R041.datum070.root Elkies28.K28R041.datum071.root
    8286 8287 8288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum069 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum069 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum070 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum070 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum071 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum071 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135042) =
      [(8286, 2), (8287, 2), (8288, 2)])

/-- Fully split scalar CSR row 135043, above 84793. -/
theorem row_135043 : ordinaryPi (FullData.A.row (135043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84793) := ⟨Elkies28.K28R041.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135043 : Fin 149155) 84793
    Elkies28.K28R041.datum072.translatedRoot Elkies28.K28R041.datum073.translatedRoot Elkies28.K28R041.datum074.translatedRoot
    Elkies28.K28R041.datum072.exponent Elkies28.K28R041.datum073.exponent Elkies28.K28R041.datum074.exponent
    Elkies28.K28R041.datum072.root Elkies28.K28R041.datum073.root Elkies28.K28R041.datum074.root
    8289 8290 8291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum072 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum072 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum073 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum073 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum074 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum074 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135043) =
      [(8289, 2), (8290, 2), (8291, 2)])

/-- Fully split scalar CSR row 135044, above 84913. -/
theorem row_135044 : ordinaryPi (FullData.A.row (135044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84913) := ⟨Elkies28.K28R041.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135044 : Fin 149155) 84913
    Elkies28.K28R041.datum081.translatedRoot Elkies28.K28R041.datum082.translatedRoot Elkies28.K28R041.datum083.translatedRoot
    Elkies28.K28R041.datum081.exponent Elkies28.K28R041.datum082.exponent Elkies28.K28R041.datum083.exponent
    Elkies28.K28R041.datum081.root Elkies28.K28R041.datum082.root Elkies28.K28R041.datum083.root
    8298 8299 8300
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum081 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum081 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum082 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum082 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum083 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum083 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8300, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135044) =
      [(8298, 2), (8299, 2), (8300, 2)])

/-- Fully split scalar CSR row 135045, above 84961. -/
theorem row_135045 : ordinaryPi (FullData.A.row (135045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84961) := ⟨Elkies28.K28R041.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135045 : Fin 149155) 84961
    Elkies28.K28R041.datum084.translatedRoot Elkies28.K28R041.datum085.translatedRoot Elkies28.K28R041.datum086.translatedRoot
    Elkies28.K28R041.datum084.exponent Elkies28.K28R041.datum085.exponent Elkies28.K28R041.datum086.exponent
    Elkies28.K28R041.datum084.root Elkies28.K28R041.datum085.root Elkies28.K28R041.datum086.root
    8301 8302 8303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum084 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum084 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum085 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum085 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum086 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum086 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135045) =
      [(8301, 2), (8302, 2), (8303, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
