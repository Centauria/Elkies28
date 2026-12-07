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
/-- Fully split scalar CSR row 134145, above 28591. -/
theorem row_134145 : ordinaryPi (FullData.A.row (134145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 28591) := ⟨Elkies28.K28R015.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134145 : Fin 149155) 28591
    Elkies28.K28R015.datum057.translatedRoot Elkies28.K28R015.datum058.translatedRoot Elkies28.K28R015.datum059.translatedRoot
    Elkies28.K28R015.datum057.exponent Elkies28.K28R015.datum058.exponent Elkies28.K28R015.datum059.exponent
    Elkies28.K28R015.datum057.root Elkies28.K28R015.datum058.root Elkies28.K28R015.datum059.root
    3072 3073 3074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum057 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum057 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum058 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum058 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum059 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum059 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134145) =
      [(3072, 2), (3073, 2), (3074, 2)])

/-- Fully split scalar CSR row 134146, above 28619. -/
theorem row_134146 : ordinaryPi (FullData.A.row (134146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 28619) := ⟨Elkies28.K28R015.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134146 : Fin 149155) 28619
    Elkies28.K28R015.datum062.translatedRoot Elkies28.K28R015.datum063.translatedRoot Elkies28.K28R015.datum064.translatedRoot
    Elkies28.K28R015.datum062.exponent Elkies28.K28R015.datum063.exponent Elkies28.K28R015.datum064.exponent
    Elkies28.K28R015.datum062.root Elkies28.K28R015.datum063.root Elkies28.K28R015.datum064.root
    3077 3078 3079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum062 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum062 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum063 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum063 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum064 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum064 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134146) =
      [(3077, 2), (3078, 2), (3079, 2)])

/-- Fully split scalar CSR row 134147, above 28859. -/
theorem row_134147 : ordinaryPi (FullData.A.row (134147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 28859) := ⟨Elkies28.K28R015.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134147 : Fin 149155) 28859
    Elkies28.K28R015.datum081.translatedRoot Elkies28.K28R015.datum082.translatedRoot Elkies28.K28R015.datum083.translatedRoot
    Elkies28.K28R015.datum081.exponent Elkies28.K28R015.datum082.exponent Elkies28.K28R015.datum083.exponent
    Elkies28.K28R015.datum081.root Elkies28.K28R015.datum082.root Elkies28.K28R015.datum083.root
    3096 3097 3098
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum081 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum081 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum082 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum082 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum083 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum083 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3098, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134147) =
      [(3096, 2), (3097, 2), (3098, 2)])

/-- Fully split scalar CSR row 134148, above 28871. -/
theorem row_134148 : ordinaryPi (FullData.A.row (134148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 28871) := ⟨Elkies28.K28R015.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134148 : Fin 149155) 28871
    Elkies28.K28R015.datum085.translatedRoot Elkies28.K28R015.datum086.translatedRoot Elkies28.K28R015.datum087.translatedRoot
    Elkies28.K28R015.datum085.exponent Elkies28.K28R015.datum086.exponent Elkies28.K28R015.datum087.exponent
    Elkies28.K28R015.datum085.root Elkies28.K28R015.datum086.root Elkies28.K28R015.datum087.root
    3100 3101 3102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum085 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum085 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum086 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum086 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum087 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum087 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134148) =
      [(3100, 2), (3101, 2), (3102, 2)])

/-- Fully split scalar CSR row 134149, above 28879. -/
theorem row_134149 : ordinaryPi (FullData.A.row (134149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 28879) := ⟨Elkies28.K28R015.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134149 : Fin 149155) 28879
    Elkies28.K28R015.datum088.translatedRoot Elkies28.K28R015.datum089.translatedRoot Elkies28.K28R015.datum090.translatedRoot
    Elkies28.K28R015.datum088.exponent Elkies28.K28R015.datum089.exponent Elkies28.K28R015.datum090.exponent
    Elkies28.K28R015.datum088.root Elkies28.K28R015.datum089.root Elkies28.K28R015.datum090.root
    3103 3104 3105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum088 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum088 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum089 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum089 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum090 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum090 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134149) =
      [(3103, 2), (3104, 2), (3105, 2)])

/-- Fully split scalar CSR row 134150, above 29009. -/
theorem row_134150 : ordinaryPi (FullData.A.row (134150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29009) := ⟨Elkies28.K28R015.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134150 : Fin 149155) 29009
    Elkies28.K28R015.datum096.translatedRoot Elkies28.K28R015.datum097.translatedRoot Elkies28.K28R015.datum098.translatedRoot
    Elkies28.K28R015.datum096.exponent Elkies28.K28R015.datum097.exponent Elkies28.K28R015.datum098.exponent
    Elkies28.K28R015.datum096.root Elkies28.K28R015.datum097.root Elkies28.K28R015.datum098.root
    3111 3112 3113
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum096 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum096 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum097 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum097 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum098 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum098 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3113, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134150) =
      [(3111, 2), (3112, 2), (3113, 2)])

/-- Fully split scalar CSR row 134151, above 29023. -/
theorem row_134151 : ordinaryPi (FullData.A.row (134151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29023) := ⟨Elkies28.K28R015.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134151 : Fin 149155) 29023
    Elkies28.K28R015.datum099.translatedRoot Elkies28.K28R015.datum100.translatedRoot Elkies28.K28R015.datum101.translatedRoot
    Elkies28.K28R015.datum099.exponent Elkies28.K28R015.datum100.exponent Elkies28.K28R015.datum101.exponent
    Elkies28.K28R015.datum099.root Elkies28.K28R015.datum100.root Elkies28.K28R015.datum101.root
    3114 3115 3116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum099 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum099 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum100 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum100 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum101 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum101 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum101 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134151) =
      [(3114, 2), (3115, 2), (3116, 2)])

/-- Fully split scalar CSR row 134152, above 29137. -/
theorem row_134152 : ordinaryPi (FullData.A.row (134152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29137) := ⟨Elkies28.K28R015.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134152 : Fin 149155) 29137
    Elkies28.K28R015.datum108.translatedRoot Elkies28.K28R015.datum109.translatedRoot Elkies28.K28R015.datum110.translatedRoot
    Elkies28.K28R015.datum108.exponent Elkies28.K28R015.datum109.exponent Elkies28.K28R015.datum110.exponent
    Elkies28.K28R015.datum108.root Elkies28.K28R015.datum109.root Elkies28.K28R015.datum110.root
    3123 3124 3125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum108 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum108 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum109 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum109 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum110 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum110 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134152) =
      [(3123, 2), (3124, 2), (3125, 2)])

/-- Fully split scalar CSR row 134153, above 29153. -/
theorem row_134153 : ordinaryPi (FullData.A.row (134153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29153) := ⟨Elkies28.K28R015.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134153 : Fin 149155) 29153
    Elkies28.K28R015.datum112.translatedRoot Elkies28.K28R015.datum113.translatedRoot Elkies28.K28R015.datum114.translatedRoot
    Elkies28.K28R015.datum112.exponent Elkies28.K28R015.datum113.exponent Elkies28.K28R015.datum114.exponent
    Elkies28.K28R015.datum112.root Elkies28.K28R015.datum113.root Elkies28.K28R015.datum114.root
    3127 3128 3129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum112 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum112 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum113 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum113 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum114 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum114 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134153) =
      [(3127, 2), (3128, 2), (3129, 2)])

/-- Fully split scalar CSR row 134154, above 29167. -/
theorem row_134154 : ordinaryPi (FullData.A.row (134154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29167) := ⟨Elkies28.K28R015.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134154 : Fin 149155) 29167
    Elkies28.K28R015.datum115.translatedRoot Elkies28.K28R015.datum116.translatedRoot Elkies28.K28R015.datum117.translatedRoot
    Elkies28.K28R015.datum115.exponent Elkies28.K28R015.datum116.exponent Elkies28.K28R015.datum117.exponent
    Elkies28.K28R015.datum115.root Elkies28.K28R015.datum116.root Elkies28.K28R015.datum117.root
    3130 3131 3132
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum115 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum115 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum116 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum116 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum117 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum117 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3132, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134154) =
      [(3130, 2), (3131, 2), (3132, 2)])

/-- Fully split scalar CSR row 134155, above 29287. -/
theorem row_134155 : ordinaryPi (FullData.A.row (134155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29287) := ⟨Elkies28.K28R015.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134155 : Fin 149155) 29287
    Elkies28.K28R015.datum125.translatedRoot Elkies28.K28R015.datum126.translatedRoot Elkies28.K28R015.datum127.translatedRoot
    Elkies28.K28R015.datum125.exponent Elkies28.K28R015.datum126.exponent Elkies28.K28R015.datum127.exponent
    Elkies28.K28R015.datum125.root Elkies28.K28R015.datum126.root Elkies28.K28R015.datum127.root
    3140 3141 3142
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum125 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum125 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum126 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum126 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum127 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum127 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3142, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134155) =
      [(3140, 2), (3141, 2), (3142, 2)])

/-- Fully split scalar CSR row 134156, above 29303. -/
theorem row_134156 : ordinaryPi (FullData.A.row (134156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29303) := ⟨Elkies28.K28R015.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134156 : Fin 149155) 29303
    Elkies28.K28R015.datum129.translatedRoot Elkies28.K28R015.datum130.translatedRoot Elkies28.K28R015.datum131.translatedRoot
    Elkies28.K28R015.datum129.exponent Elkies28.K28R015.datum130.exponent Elkies28.K28R015.datum131.exponent
    Elkies28.K28R015.datum129.root Elkies28.K28R015.datum130.root Elkies28.K28R015.datum131.root
    3144 3145 3146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum129 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum129 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum130 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum130 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum131 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum131 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134156) =
      [(3144, 2), (3145, 2), (3146, 2)])

/-- Fully split scalar CSR row 134157, above 29389. -/
theorem row_134157 : ordinaryPi (FullData.A.row (134157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29389) := ⟨Elkies28.K28R015.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134157 : Fin 149155) 29389
    Elkies28.K28R015.datum137.translatedRoot Elkies28.K28R015.datum138.translatedRoot Elkies28.K28R015.datum139.translatedRoot
    Elkies28.K28R015.datum137.exponent Elkies28.K28R015.datum138.exponent Elkies28.K28R015.datum139.exponent
    Elkies28.K28R015.datum137.root Elkies28.K28R015.datum138.root Elkies28.K28R015.datum139.root
    3152 3153 3154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum137 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum137 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum138 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum138 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum139 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum139 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134157) =
      [(3152, 2), (3153, 2), (3154, 2)])

/-- Fully split scalar CSR row 134158, above 29399. -/
theorem row_134158 : ordinaryPi (FullData.A.row (134158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29399) := ⟨Elkies28.K28R015.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134158 : Fin 149155) 29399
    Elkies28.K28R015.datum140.translatedRoot Elkies28.K28R015.datum141.translatedRoot Elkies28.K28R015.datum142.translatedRoot
    Elkies28.K28R015.datum140.exponent Elkies28.K28R015.datum141.exponent Elkies28.K28R015.datum142.exponent
    Elkies28.K28R015.datum140.root Elkies28.K28R015.datum141.root Elkies28.K28R015.datum142.root
    3155 3156 3157
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum140 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum140 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum141 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum141 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum142 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum142 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3157, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134158) =
      [(3155, 2), (3156, 2), (3157, 2)])

/-- Fully split scalar CSR row 134159, above 29527. -/
theorem row_134159 : ordinaryPi (FullData.A.row (134159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29527) := ⟨Elkies28.K28R015.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134159 : Fin 149155) 29527
    Elkies28.K28R015.datum147.translatedRoot Elkies28.K28R015.datum148.translatedRoot Elkies28.K28R015.datum149.translatedRoot
    Elkies28.K28R015.datum147.exponent Elkies28.K28R015.datum148.exponent Elkies28.K28R015.datum149.exponent
    Elkies28.K28R015.datum147.root Elkies28.K28R015.datum148.root Elkies28.K28R015.datum149.root
    3162 3163 3164
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum147 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum147 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum148 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum148 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum149 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum149 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3164, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134159) =
      [(3162, 2), (3163, 2), (3164, 2)])

/-- Fully split scalar CSR row 134160, above 29537. -/
theorem row_134160 : ordinaryPi (FullData.A.row (134160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29537) := ⟨Elkies28.K28R015.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134160 : Fin 149155) 29537
    Elkies28.K28R015.datum150.translatedRoot Elkies28.K28R015.datum151.translatedRoot Elkies28.K28R015.datum152.translatedRoot
    Elkies28.K28R015.datum150.exponent Elkies28.K28R015.datum151.exponent Elkies28.K28R015.datum152.exponent
    Elkies28.K28R015.datum150.root Elkies28.K28R015.datum151.root Elkies28.K28R015.datum152.root
    3165 3166 3167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum150 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum150 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum151 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum151 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum152 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum152 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134160) =
      [(3165, 2), (3166, 2), (3167, 2)])

/-- Fully split scalar CSR row 134161, above 29581. -/
theorem row_134161 : ordinaryPi (FullData.A.row (134161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29581) := ⟨Elkies28.K28R015.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134161 : Fin 149155) 29581
    Elkies28.K28R015.datum155.translatedRoot Elkies28.K28R015.datum156.translatedRoot Elkies28.K28R015.datum157.translatedRoot
    Elkies28.K28R015.datum155.exponent Elkies28.K28R015.datum156.exponent Elkies28.K28R015.datum157.exponent
    Elkies28.K28R015.datum155.root Elkies28.K28R015.datum156.root Elkies28.K28R015.datum157.root
    3170 3171 3172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum155 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum155 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum156 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum156 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum157 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum157 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134161) =
      [(3170, 2), (3171, 2), (3172, 2)])

/-- Fully split scalar CSR row 134162, above 29599. -/
theorem row_134162 : ordinaryPi (FullData.A.row (134162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29599) := ⟨Elkies28.K28R015.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134162 : Fin 149155) 29599
    Elkies28.K28R015.datum159.translatedRoot Elkies28.K28R015.datum160.translatedRoot Elkies28.K28R015.datum161.translatedRoot
    Elkies28.K28R015.datum159.exponent Elkies28.K28R015.datum160.exponent Elkies28.K28R015.datum161.exponent
    Elkies28.K28R015.datum159.root Elkies28.K28R015.datum160.root Elkies28.K28R015.datum161.root
    3174 3175 3176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum159 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum159 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum160 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum160 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum161 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum161 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134162) =
      [(3174, 2), (3175, 2), (3176, 2)])

/-- Fully split scalar CSR row 134163, above 29663. -/
theorem row_134163 : ordinaryPi (FullData.A.row (134163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29663) := ⟨Elkies28.K28R015.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134163 : Fin 149155) 29663
    Elkies28.K28R015.datum164.translatedRoot Elkies28.K28R015.datum165.translatedRoot Elkies28.K28R015.datum166.translatedRoot
    Elkies28.K28R015.datum164.exponent Elkies28.K28R015.datum165.exponent Elkies28.K28R015.datum166.exponent
    Elkies28.K28R015.datum164.root Elkies28.K28R015.datum165.root Elkies28.K28R015.datum166.root
    3179 3180 3181
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum164 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum164 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum165 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum165 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum166 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum166 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3181, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134163) =
      [(3179, 2), (3180, 2), (3181, 2)])

/-- Fully split scalar CSR row 134164, above 29761. -/
theorem row_134164 : ordinaryPi (FullData.A.row (134164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29761) := ⟨Elkies28.K28R015.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134164 : Fin 149155) 29761
    Elkies28.K28R015.datum172.translatedRoot Elkies28.K28R015.datum173.translatedRoot Elkies28.K28R015.datum174.translatedRoot
    Elkies28.K28R015.datum172.exponent Elkies28.K28R015.datum173.exponent Elkies28.K28R015.datum174.exponent
    Elkies28.K28R015.datum172.root Elkies28.K28R015.datum173.root Elkies28.K28R015.datum174.root
    3187 3188 3189
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum172 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum172 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum173 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum173 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum174 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum174 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3189, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134164) =
      [(3187, 2), (3188, 2), (3189, 2)])

/-- Fully split scalar CSR row 134165, above 29803. -/
theorem row_134165 : ordinaryPi (FullData.A.row (134165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29803) := ⟨Elkies28.K28R015.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134165 : Fin 149155) 29803
    Elkies28.K28R015.datum176.translatedRoot Elkies28.K28R015.datum177.translatedRoot Elkies28.K28R015.datum178.translatedRoot
    Elkies28.K28R015.datum176.exponent Elkies28.K28R015.datum177.exponent Elkies28.K28R015.datum178.exponent
    Elkies28.K28R015.datum176.root Elkies28.K28R015.datum177.root Elkies28.K28R015.datum178.root
    3191 3192 3193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum176 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum176 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum177 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum177 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum178 ∈ Elkies28.K28C015.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum178 ∈ Elkies28.K28T00N001.rawData := by
        rw [Elkies28.K28T00N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134165) =
      [(3191, 2), (3192, 2), (3193, 2)])

/-- Fully split scalar CSR row 134166, above 29921. -/
theorem row_134166 : ordinaryPi (FullData.A.row (134166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29921) := ⟨Elkies28.K28R015.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134166 : Fin 149155) 29921
    Elkies28.K28R015.datum185.translatedRoot Elkies28.K28R015.datum186.translatedRoot Elkies28.K28R015.datum187.translatedRoot
    Elkies28.K28R015.datum185.exponent Elkies28.K28R015.datum186.exponent Elkies28.K28R015.datum187.exponent
    Elkies28.K28R015.datum185.root Elkies28.K28R015.datum186.root Elkies28.K28R015.datum187.root
    3200 3201 3202
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum185 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum185 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum186 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum186 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum187 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum187 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3202, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134166) =
      [(3200, 2), (3201, 2), (3202, 2)])

/-- Fully split scalar CSR row 134167, above 29927. -/
theorem row_134167 : ordinaryPi (FullData.A.row (134167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29927) := ⟨Elkies28.K28R015.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134167 : Fin 149155) 29927
    Elkies28.K28R015.datum188.translatedRoot Elkies28.K28R015.datum189.translatedRoot Elkies28.K28R015.datum190.translatedRoot
    Elkies28.K28R015.datum188.exponent Elkies28.K28R015.datum189.exponent Elkies28.K28R015.datum190.exponent
    Elkies28.K28R015.datum188.root Elkies28.K28R015.datum189.root Elkies28.K28R015.datum190.root
    3203 3204 3205
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum188 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum188 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum189 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum189 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum190 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum190 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3205, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134167) =
      [(3203, 2), (3204, 2), (3205, 2)])

/-- Fully split scalar CSR row 134168, above 29983. -/
theorem row_134168 : ordinaryPi (FullData.A.row (134168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29983) := ⟨Elkies28.K28R015.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134168 : Fin 149155) 29983
    Elkies28.K28R015.datum193.translatedRoot Elkies28.K28R015.datum194.translatedRoot Elkies28.K28R015.datum195.translatedRoot
    Elkies28.K28R015.datum193.exponent Elkies28.K28R015.datum194.exponent Elkies28.K28R015.datum195.exponent
    Elkies28.K28R015.datum193.root Elkies28.K28R015.datum194.root Elkies28.K28R015.datum195.root
    3208 3209 3210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum193 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum193 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum194 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum194 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum195 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum195 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134168) =
      [(3208, 2), (3209, 2), (3210, 2)])

/-- Fully split scalar CSR row 134169, above 29989. -/
theorem row_134169 : ordinaryPi (FullData.A.row (134169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 29989) := ⟨Elkies28.K28R015.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134169 : Fin 149155) 29989
    Elkies28.K28R015.datum196.translatedRoot Elkies28.K28R015.datum197.translatedRoot Elkies28.K28R015.datum198.translatedRoot
    Elkies28.K28R015.datum196.exponent Elkies28.K28R015.datum197.exponent Elkies28.K28R015.datum198.exponent
    Elkies28.K28R015.datum196.root Elkies28.K28R015.datum197.root Elkies28.K28R015.datum198.root
    3211 3212 3213
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum196 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum196 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum197 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum197 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum198 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum198 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R015.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R015.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3213, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134169) =
      [(3211, 2), (3212, 2), (3213, 2)])

/-- Fully split scalar CSR row 134170, above 30071. -/
theorem row_134170 : ordinaryPi (FullData.A.row (134170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 30071) := ⟨Elkies28.K28R016.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134170 : Fin 149155) 30071
    Elkies28.K28R016.datum001.translatedRoot Elkies28.K28R016.datum002.translatedRoot Elkies28.K28R016.datum003.translatedRoot
    Elkies28.K28R016.datum001.exponent Elkies28.K28R016.datum002.exponent Elkies28.K28R016.datum003.exponent
    Elkies28.K28R016.datum001.root Elkies28.K28R016.datum002.root Elkies28.K28R016.datum003.root
    3216 3217 3218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum001 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum001 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum002 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum002 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum003 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum003 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134170) =
      [(3216, 2), (3217, 2), (3218, 2)])

/-- Fully split scalar CSR row 134171, above 30097. -/
theorem row_134171 : ordinaryPi (FullData.A.row (134171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 30097) := ⟨Elkies28.K28R016.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134171 : Fin 149155) 30097
    Elkies28.K28R016.datum006.translatedRoot Elkies28.K28R016.datum007.translatedRoot Elkies28.K28R016.datum008.translatedRoot
    Elkies28.K28R016.datum006.exponent Elkies28.K28R016.datum007.exponent Elkies28.K28R016.datum008.exponent
    Elkies28.K28R016.datum006.root Elkies28.K28R016.datum007.root Elkies28.K28R016.datum008.root
    3221 3222 3223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum006 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum006 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum007 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum007 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum008 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum008 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134171) =
      [(3221, 2), (3222, 2), (3223, 2)])

/-- Fully split scalar CSR row 134172, above 30119. -/
theorem row_134172 : ordinaryPi (FullData.A.row (134172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 30119) := ⟨Elkies28.K28R016.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134172 : Fin 149155) 30119
    Elkies28.K28R016.datum011.translatedRoot Elkies28.K28R016.datum012.translatedRoot Elkies28.K28R016.datum013.translatedRoot
    Elkies28.K28R016.datum011.exponent Elkies28.K28R016.datum012.exponent Elkies28.K28R016.datum013.exponent
    Elkies28.K28R016.datum011.root Elkies28.K28R016.datum012.root Elkies28.K28R016.datum013.root
    3226 3227 3228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum011 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum011 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum012 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum012 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum013 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum013 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134172) =
      [(3226, 2), (3227, 2), (3228, 2)])

/-- Fully split scalar CSR row 134173, above 30133. -/
theorem row_134173 : ordinaryPi (FullData.A.row (134173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 30133) := ⟨Elkies28.K28R016.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134173 : Fin 149155) 30133
    Elkies28.K28R016.datum014.translatedRoot Elkies28.K28R016.datum015.translatedRoot Elkies28.K28R016.datum016.translatedRoot
    Elkies28.K28R016.datum014.exponent Elkies28.K28R016.datum015.exponent Elkies28.K28R016.datum016.exponent
    Elkies28.K28R016.datum014.root Elkies28.K28R016.datum015.root Elkies28.K28R016.datum016.root
    3229 3230 3231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum014 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum014 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum015 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum015 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum016 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum016 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134173) =
      [(3229, 2), (3230, 2), (3231, 2)])

/-- Fully split scalar CSR row 134174, above 30187. -/
theorem row_134174 : ordinaryPi (FullData.A.row (134174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 30187) := ⟨Elkies28.K28R016.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134174 : Fin 149155) 30187
    Elkies28.K28R016.datum020.translatedRoot Elkies28.K28R016.datum021.translatedRoot Elkies28.K28R016.datum022.translatedRoot
    Elkies28.K28R016.datum020.exponent Elkies28.K28R016.datum021.exponent Elkies28.K28R016.datum022.exponent
    Elkies28.K28R016.datum020.root Elkies28.K28R016.datum021.root Elkies28.K28R016.datum022.root
    3235 3236 3237
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum020 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum020 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum020 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum021 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum021 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum022 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum022 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3237, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134174) =
      [(3235, 2), (3236, 2), (3237, 2)])

/-- Fully split scalar CSR row 134175, above 30259. -/
theorem row_134175 : ordinaryPi (FullData.A.row (134175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 30259) := ⟨Elkies28.K28R016.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134175 : Fin 149155) 30259
    Elkies28.K28R016.datum026.translatedRoot Elkies28.K28R016.datum027.translatedRoot Elkies28.K28R016.datum028.translatedRoot
    Elkies28.K28R016.datum026.exponent Elkies28.K28R016.datum027.exponent Elkies28.K28R016.datum028.exponent
    Elkies28.K28R016.datum026.root Elkies28.K28R016.datum027.root Elkies28.K28R016.datum028.root
    3241 3242 3243
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum026 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum026 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum027 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum027 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum028 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum028 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3243, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134175) =
      [(3241, 2), (3242, 2), (3243, 2)])

/-- Fully split scalar CSR row 134176, above 30269. -/
theorem row_134176 : ordinaryPi (FullData.A.row (134176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 30269) := ⟨Elkies28.K28R016.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134176 : Fin 149155) 30269
    Elkies28.K28R016.datum029.translatedRoot Elkies28.K28R016.datum030.translatedRoot Elkies28.K28R016.datum031.translatedRoot
    Elkies28.K28R016.datum029.exponent Elkies28.K28R016.datum030.exponent Elkies28.K28R016.datum031.exponent
    Elkies28.K28R016.datum029.root Elkies28.K28R016.datum030.root Elkies28.K28R016.datum031.root
    3244 3245 3246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum029 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum029 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum030 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum030 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum031 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum031 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134176) =
      [(3244, 2), (3245, 2), (3246, 2)])

/-- Fully split scalar CSR row 134177, above 30307. -/
theorem row_134177 : ordinaryPi (FullData.A.row (134177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 30307) := ⟨Elkies28.K28R016.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134177 : Fin 149155) 30307
    Elkies28.K28R016.datum033.translatedRoot Elkies28.K28R016.datum034.translatedRoot Elkies28.K28R016.datum035.translatedRoot
    Elkies28.K28R016.datum033.exponent Elkies28.K28R016.datum034.exponent Elkies28.K28R016.datum035.exponent
    Elkies28.K28R016.datum033.root Elkies28.K28R016.datum034.root Elkies28.K28R016.datum035.root
    3248 3249 3250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum033 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum033 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum034 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum034 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum035 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum035 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134177) =
      [(3248, 2), (3249, 2), (3250, 2)])

/-- Fully split scalar CSR row 134178, above 30313. -/
theorem row_134178 : ordinaryPi (FullData.A.row (134178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 30313) := ⟨Elkies28.K28R016.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134178 : Fin 149155) 30313
    Elkies28.K28R016.datum036.translatedRoot Elkies28.K28R016.datum037.translatedRoot Elkies28.K28R016.datum038.translatedRoot
    Elkies28.K28R016.datum036.exponent Elkies28.K28R016.datum037.exponent Elkies28.K28R016.datum038.exponent
    Elkies28.K28R016.datum036.root Elkies28.K28R016.datum037.root Elkies28.K28R016.datum038.root
    3251 3252 3253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum036 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum036 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum037 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum037 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum038 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum038 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum038 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134178) =
      [(3251, 2), (3252, 2), (3253, 2)])

/-- Fully split scalar CSR row 134179, above 30341. -/
theorem row_134179 : ordinaryPi (FullData.A.row (134179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 30341) := ⟨Elkies28.K28R016.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134179 : Fin 149155) 30341
    Elkies28.K28R016.datum041.translatedRoot Elkies28.K28R016.datum042.translatedRoot Elkies28.K28R016.datum043.translatedRoot
    Elkies28.K28R016.datum041.exponent Elkies28.K28R016.datum042.exponent Elkies28.K28R016.datum043.exponent
    Elkies28.K28R016.datum041.root Elkies28.K28R016.datum042.root Elkies28.K28R016.datum043.root
    3256 3257 3258
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum041 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum041 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum042 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum042 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum042 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum043 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum043 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3258, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134179) =
      [(3256, 2), (3257, 2), (3258, 2)])

/-- Fully split scalar CSR row 134180, above 30431. -/
theorem row_134180 : ordinaryPi (FullData.A.row (134180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 30431) := ⟨Elkies28.K28R016.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134180 : Fin 149155) 30431
    Elkies28.K28R016.datum049.translatedRoot Elkies28.K28R016.datum050.translatedRoot Elkies28.K28R016.datum051.translatedRoot
    Elkies28.K28R016.datum049.exponent Elkies28.K28R016.datum050.exponent Elkies28.K28R016.datum051.exponent
    Elkies28.K28R016.datum049.root Elkies28.K28R016.datum050.root Elkies28.K28R016.datum051.root
    3264 3265 3266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum049 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum049 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum050 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum050 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum051 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum051 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134180) =
      [(3264, 2), (3265, 2), (3266, 2)])

/-- Fully split scalar CSR row 134181, above 30553. -/
theorem row_134181 : ordinaryPi (FullData.A.row (134181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 30553) := ⟨Elkies28.K28R016.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134181 : Fin 149155) 30553
    Elkies28.K28R016.datum058.translatedRoot Elkies28.K28R016.datum059.translatedRoot Elkies28.K28R016.datum060.translatedRoot
    Elkies28.K28R016.datum058.exponent Elkies28.K28R016.datum059.exponent Elkies28.K28R016.datum060.exponent
    Elkies28.K28R016.datum058.root Elkies28.K28R016.datum059.root Elkies28.K28R016.datum060.root
    3273 3274 3275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum058 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum058 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum059 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum059 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum060 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum060 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134181) =
      [(3273, 2), (3274, 2), (3275, 2)])

/-- Fully split scalar CSR row 134182, above 31019. -/
theorem row_134182 : ordinaryPi (FullData.A.row (134182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31019) := ⟨Elkies28.K28R016.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134182 : Fin 149155) 31019
    Elkies28.K28R016.datum084.translatedRoot Elkies28.K28R016.datum085.translatedRoot Elkies28.K28R016.datum086.translatedRoot
    Elkies28.K28R016.datum084.exponent Elkies28.K28R016.datum085.exponent Elkies28.K28R016.datum086.exponent
    Elkies28.K28R016.datum084.root Elkies28.K28R016.datum085.root Elkies28.K28R016.datum086.root
    3299 3300 3301
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum084 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum084 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum085 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum085 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum086 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum086 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3301, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134182) =
      [(3299, 2), (3300, 2), (3301, 2)])

/-- Fully split scalar CSR row 134183, above 31081. -/
theorem row_134183 : ordinaryPi (FullData.A.row (134183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31081) := ⟨Elkies28.K28R016.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134183 : Fin 149155) 31081
    Elkies28.K28R016.datum091.translatedRoot Elkies28.K28R016.datum092.translatedRoot Elkies28.K28R016.datum093.translatedRoot
    Elkies28.K28R016.datum091.exponent Elkies28.K28R016.datum092.exponent Elkies28.K28R016.datum093.exponent
    Elkies28.K28R016.datum091.root Elkies28.K28R016.datum092.root Elkies28.K28R016.datum093.root
    3306 3307 3308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum091 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum091 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum092 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum092 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum093 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum093 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134183) =
      [(3306, 2), (3307, 2), (3308, 2)])

/-- Fully split scalar CSR row 134184, above 31121. -/
theorem row_134184 : ordinaryPi (FullData.A.row (134184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31121) := ⟨Elkies28.K28R016.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134184 : Fin 149155) 31121
    Elkies28.K28R016.datum095.translatedRoot Elkies28.K28R016.datum096.translatedRoot Elkies28.K28R016.datum097.translatedRoot
    Elkies28.K28R016.datum095.exponent Elkies28.K28R016.datum096.exponent Elkies28.K28R016.datum097.exponent
    Elkies28.K28R016.datum095.root Elkies28.K28R016.datum096.root Elkies28.K28R016.datum097.root
    3310 3311 3312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum095 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum095 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum096 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum096 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum097 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum097 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134184) =
      [(3310, 2), (3311, 2), (3312, 2)])

/-- Fully split scalar CSR row 134185, above 31379. -/
theorem row_134185 : ordinaryPi (FullData.A.row (134185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31379) := ⟨Elkies28.K28R016.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134185 : Fin 149155) 31379
    Elkies28.K28R016.datum118.translatedRoot Elkies28.K28R016.datum119.translatedRoot Elkies28.K28R016.datum120.translatedRoot
    Elkies28.K28R016.datum118.exponent Elkies28.K28R016.datum119.exponent Elkies28.K28R016.datum120.exponent
    Elkies28.K28R016.datum118.root Elkies28.K28R016.datum119.root Elkies28.K28R016.datum120.root
    3333 3334 3335
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum118 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum118 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum119 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum119 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum120 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum120 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3335, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134185) =
      [(3333, 2), (3334, 2), (3335, 2)])

/-- Fully split scalar CSR row 134186, above 31481. -/
theorem row_134186 : ordinaryPi (FullData.A.row (134186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31481) := ⟨Elkies28.K28R016.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134186 : Fin 149155) 31481
    Elkies28.K28R016.datum126.translatedRoot Elkies28.K28R016.datum127.translatedRoot Elkies28.K28R016.datum128.translatedRoot
    Elkies28.K28R016.datum126.exponent Elkies28.K28R016.datum127.exponent Elkies28.K28R016.datum128.exponent
    Elkies28.K28R016.datum126.root Elkies28.K28R016.datum127.root Elkies28.K28R016.datum128.root
    3341 3342 3343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum126 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum126 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum127 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum127 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum128 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum128 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134186) =
      [(3341, 2), (3342, 2), (3343, 2)])

/-- Fully split scalar CSR row 134187, above 31511. -/
theorem row_134187 : ordinaryPi (FullData.A.row (134187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31511) := ⟨Elkies28.K28R016.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134187 : Fin 149155) 31511
    Elkies28.K28R016.datum130.translatedRoot Elkies28.K28R016.datum131.translatedRoot Elkies28.K28R016.datum132.translatedRoot
    Elkies28.K28R016.datum130.exponent Elkies28.K28R016.datum131.exponent Elkies28.K28R016.datum132.exponent
    Elkies28.K28R016.datum130.root Elkies28.K28R016.datum131.root Elkies28.K28R016.datum132.root
    3345 3346 3347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum130 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum130 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum131 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum131 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum132 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum132 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134187) =
      [(3345, 2), (3346, 2), (3347, 2)])

/-- Fully split scalar CSR row 134188, above 31517. -/
theorem row_134188 : ordinaryPi (FullData.A.row (134188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31517) := ⟨Elkies28.K28R016.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134188 : Fin 149155) 31517
    Elkies28.K28R016.datum134.translatedRoot Elkies28.K28R016.datum135.translatedRoot Elkies28.K28R016.datum136.translatedRoot
    Elkies28.K28R016.datum134.exponent Elkies28.K28R016.datum135.exponent Elkies28.K28R016.datum136.exponent
    Elkies28.K28R016.datum134.root Elkies28.K28R016.datum135.root Elkies28.K28R016.datum136.root
    3349 3350 3351
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum134 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum134 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum135 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum135 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum136 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum136 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3351, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134188) =
      [(3349, 2), (3350, 2), (3351, 2)])

/-- Fully split scalar CSR row 134189, above 31649. -/
theorem row_134189 : ordinaryPi (FullData.A.row (134189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31649) := ⟨Elkies28.K28R016.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134189 : Fin 149155) 31649
    Elkies28.K28R016.datum145.translatedRoot Elkies28.K28R016.datum146.translatedRoot Elkies28.K28R016.datum147.translatedRoot
    Elkies28.K28R016.datum145.exponent Elkies28.K28R016.datum146.exponent Elkies28.K28R016.datum147.exponent
    Elkies28.K28R016.datum145.root Elkies28.K28R016.datum146.root Elkies28.K28R016.datum147.root
    3360 3361 3362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum145 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum145 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum146 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum146 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum147 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum147 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134189) =
      [(3360, 2), (3361, 2), (3362, 2)])

/-- Fully split scalar CSR row 134190, above 31817. -/
theorem row_134190 : ordinaryPi (FullData.A.row (134190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31817) := ⟨Elkies28.K28R016.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134190 : Fin 149155) 31817
    Elkies28.K28R016.datum157.translatedRoot Elkies28.K28R016.datum158.translatedRoot Elkies28.K28R016.datum159.translatedRoot
    Elkies28.K28R016.datum157.exponent Elkies28.K28R016.datum158.exponent Elkies28.K28R016.datum159.exponent
    Elkies28.K28R016.datum157.root Elkies28.K28R016.datum158.root Elkies28.K28R016.datum159.root
    3372 3373 3374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum157 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum157 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum158 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum158 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum159 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum159 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134190) =
      [(3372, 2), (3373, 2), (3374, 2)])

/-- Fully split scalar CSR row 134191, above 31849. -/
theorem row_134191 : ordinaryPi (FullData.A.row (134191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31849) := ⟨Elkies28.K28R016.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134191 : Fin 149155) 31849
    Elkies28.K28R016.datum160.translatedRoot Elkies28.K28R016.datum161.translatedRoot Elkies28.K28R016.datum162.translatedRoot
    Elkies28.K28R016.datum160.exponent Elkies28.K28R016.datum161.exponent Elkies28.K28R016.datum162.exponent
    Elkies28.K28R016.datum160.root Elkies28.K28R016.datum161.root Elkies28.K28R016.datum162.root
    3375 3376 3377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum160 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum160 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum161 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum161 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum162 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum162 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134191) =
      [(3375, 2), (3376, 2), (3377, 2)])

/-- Fully split scalar CSR row 134192, above 31859. -/
theorem row_134192 : ordinaryPi (FullData.A.row (134192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31859) := ⟨Elkies28.K28R016.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134192 : Fin 149155) 31859
    Elkies28.K28R016.datum163.translatedRoot Elkies28.K28R016.datum164.translatedRoot Elkies28.K28R016.datum165.translatedRoot
    Elkies28.K28R016.datum163.exponent Elkies28.K28R016.datum164.exponent Elkies28.K28R016.datum165.exponent
    Elkies28.K28R016.datum163.root Elkies28.K28R016.datum164.root Elkies28.K28R016.datum165.root
    3378 3379 3380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum163 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum163 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum164 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum164 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum165 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum165 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134192) =
      [(3378, 2), (3379, 2), (3380, 2)])

/-- Fully split scalar CSR row 134193, above 31891. -/
theorem row_134193 : ordinaryPi (FullData.A.row (134193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31891) := ⟨Elkies28.K28R016.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134193 : Fin 149155) 31891
    Elkies28.K28R016.datum166.translatedRoot Elkies28.K28R016.datum167.translatedRoot Elkies28.K28R016.datum168.translatedRoot
    Elkies28.K28R016.datum166.exponent Elkies28.K28R016.datum167.exponent Elkies28.K28R016.datum168.exponent
    Elkies28.K28R016.datum166.root Elkies28.K28R016.datum167.root Elkies28.K28R016.datum168.root
    3381 3382 3383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum166 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum166 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum167 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum167 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum168 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum168 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134193) =
      [(3381, 2), (3382, 2), (3383, 2)])

/-- Fully split scalar CSR row 134194, above 31957. -/
theorem row_134194 : ordinaryPi (FullData.A.row (134194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31957) := ⟨Elkies28.K28R016.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134194 : Fin 149155) 31957
    Elkies28.K28R016.datum170.translatedRoot Elkies28.K28R016.datum171.translatedRoot Elkies28.K28R016.datum172.translatedRoot
    Elkies28.K28R016.datum170.exponent Elkies28.K28R016.datum171.exponent Elkies28.K28R016.datum172.exponent
    Elkies28.K28R016.datum170.root Elkies28.K28R016.datum171.root Elkies28.K28R016.datum172.root
    3385 3386 3387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum170 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum170 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum171 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum171 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum172 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum172 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134194) =
      [(3385, 2), (3386, 2), (3387, 2)])

/-- Fully split scalar CSR row 134195, above 31981. -/
theorem row_134195 : ordinaryPi (FullData.A.row (134195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 31981) := ⟨Elkies28.K28R016.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134195 : Fin 149155) 31981
    Elkies28.K28R016.datum175.translatedRoot Elkies28.K28R016.datum176.translatedRoot Elkies28.K28R016.datum177.translatedRoot
    Elkies28.K28R016.datum175.exponent Elkies28.K28R016.datum176.exponent Elkies28.K28R016.datum177.exponent
    Elkies28.K28R016.datum175.root Elkies28.K28R016.datum176.root Elkies28.K28R016.datum177.root
    3390 3391 3392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum175 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum175 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum176 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum176 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum177 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum177 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134195) =
      [(3390, 2), (3391, 2), (3392, 2)])

/-- Fully split scalar CSR row 134196, above 32051. -/
theorem row_134196 : ordinaryPi (FullData.A.row (134196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 32051) := ⟨Elkies28.K28R016.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134196 : Fin 149155) 32051
    Elkies28.K28R016.datum181.translatedRoot Elkies28.K28R016.datum182.translatedRoot Elkies28.K28R016.datum183.translatedRoot
    Elkies28.K28R016.datum181.exponent Elkies28.K28R016.datum182.exponent Elkies28.K28R016.datum183.exponent
    Elkies28.K28R016.datum181.root Elkies28.K28R016.datum182.root Elkies28.K28R016.datum183.root
    3396 3397 3398
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum181 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum181 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum182 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum182 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum183 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum183 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3398, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134196) =
      [(3396, 2), (3397, 2), (3398, 2)])

/-- Fully split scalar CSR row 134197, above 32063. -/
theorem row_134197 : ordinaryPi (FullData.A.row (134197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 32063) := ⟨Elkies28.K28R016.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134197 : Fin 149155) 32063
    Elkies28.K28R016.datum184.translatedRoot Elkies28.K28R016.datum185.translatedRoot Elkies28.K28R016.datum186.translatedRoot
    Elkies28.K28R016.datum184.exponent Elkies28.K28R016.datum185.exponent Elkies28.K28R016.datum186.exponent
    Elkies28.K28R016.datum184.root Elkies28.K28R016.datum185.root Elkies28.K28R016.datum186.root
    3399 3400 3401
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum184 ∈ Elkies28.K28C016.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum184 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum185 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum185 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum186 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum186 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3401, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134197) =
      [(3399, 2), (3400, 2), (3401, 2)])

/-- Fully split scalar CSR row 134198, above 32117. -/
theorem row_134198 : ordinaryPi (FullData.A.row (134198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 32117) := ⟨Elkies28.K28R016.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134198 : Fin 149155) 32117
    Elkies28.K28R016.datum189.translatedRoot Elkies28.K28R016.datum190.translatedRoot Elkies28.K28R016.datum191.translatedRoot
    Elkies28.K28R016.datum189.exponent Elkies28.K28R016.datum190.exponent Elkies28.K28R016.datum191.exponent
    Elkies28.K28R016.datum189.root Elkies28.K28R016.datum190.root Elkies28.K28R016.datum191.root
    3404 3405 3406
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum189 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum189 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum190 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum190 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum191 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum191 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3406, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134198) =
      [(3404, 2), (3405, 2), (3406, 2)])

/-- Fully split scalar CSR row 134199, above 32251. -/
theorem row_134199 : ordinaryPi (FullData.A.row (134199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 32251) := ⟨Elkies28.K28R016.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134199 : Fin 149155) 32251
    Elkies28.K28R016.datum197.translatedRoot Elkies28.K28R016.datum198.translatedRoot Elkies28.K28R016.datum199.translatedRoot
    Elkies28.K28R016.datum197.exponent Elkies28.K28R016.datum198.exponent Elkies28.K28R016.datum199.exponent
    Elkies28.K28R016.datum197.root Elkies28.K28R016.datum198.root Elkies28.K28R016.datum199.root
    3412 3413 3414
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum197 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum197 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum198 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum198 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum199 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum199 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3414, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134199) =
      [(3412, 2), (3413, 2), (3414, 2)])

/-- Fully split scalar CSR row 134200, above 32303. -/
theorem row_134200 : ordinaryPi (FullData.A.row (134200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 32303) := ⟨Elkies28.K28R017.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134200 : Fin 149155) 32303
    Elkies28.K28R017.datum003.translatedRoot Elkies28.K28R017.datum004.translatedRoot Elkies28.K28R017.datum005.translatedRoot
    Elkies28.K28R017.datum003.exponent Elkies28.K28R017.datum004.exponent Elkies28.K28R017.datum005.exponent
    Elkies28.K28R017.datum003.root Elkies28.K28R017.datum004.root Elkies28.K28R017.datum005.root
    3418 3419 3420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum003 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum003 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum004 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum004 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum005 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum005 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134200) =
      [(3418, 2), (3419, 2), (3420, 2)])

/-- Fully split scalar CSR row 134201, above 32497. -/
theorem row_134201 : ordinaryPi (FullData.A.row (134201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 32497) := ⟨Elkies28.K28R017.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134201 : Fin 149155) 32497
    Elkies28.K28R017.datum021.translatedRoot Elkies28.K28R017.datum022.translatedRoot Elkies28.K28R017.datum023.translatedRoot
    Elkies28.K28R017.datum021.exponent Elkies28.K28R017.datum022.exponent Elkies28.K28R017.datum023.exponent
    Elkies28.K28R017.datum021.root Elkies28.K28R017.datum022.root Elkies28.K28R017.datum023.root
    3436 3437 3438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum021 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum021 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum022 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum022 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum023 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum023 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134201) =
      [(3436, 2), (3437, 2), (3438, 2)])

/-- Fully split scalar CSR row 134202, above 32707. -/
theorem row_134202 : ordinaryPi (FullData.A.row (134202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 32707) := ⟨Elkies28.K28R017.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134202 : Fin 149155) 32707
    Elkies28.K28R017.datum031.translatedRoot Elkies28.K28R017.datum032.translatedRoot Elkies28.K28R017.datum033.translatedRoot
    Elkies28.K28R017.datum031.exponent Elkies28.K28R017.datum032.exponent Elkies28.K28R017.datum033.exponent
    Elkies28.K28R017.datum031.root Elkies28.K28R017.datum032.root Elkies28.K28R017.datum033.root
    3446 3447 3448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum031 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum031 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum032 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum032 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum033 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum033 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134202) =
      [(3446, 2), (3447, 2), (3448, 2)])

/-- Fully split scalar CSR row 134203, above 32887. -/
theorem row_134203 : ordinaryPi (FullData.A.row (134203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 32887) := ⟨Elkies28.K28R017.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134203 : Fin 149155) 32887
    Elkies28.K28R017.datum043.translatedRoot Elkies28.K28R017.datum044.translatedRoot Elkies28.K28R017.datum045.translatedRoot
    Elkies28.K28R017.datum043.exponent Elkies28.K28R017.datum044.exponent Elkies28.K28R017.datum045.exponent
    Elkies28.K28R017.datum043.root Elkies28.K28R017.datum044.root Elkies28.K28R017.datum045.root
    3458 3459 3460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum043 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum043 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum044 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum044 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum045 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum045 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134203) =
      [(3458, 2), (3459, 2), (3460, 2)])

/-- Fully split scalar CSR row 134204, above 32909. -/
theorem row_134204 : ordinaryPi (FullData.A.row (134204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 32909) := ⟨Elkies28.K28R017.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134204 : Fin 149155) 32909
    Elkies28.K28R017.datum046.translatedRoot Elkies28.K28R017.datum047.translatedRoot Elkies28.K28R017.datum048.translatedRoot
    Elkies28.K28R017.datum046.exponent Elkies28.K28R017.datum047.exponent Elkies28.K28R017.datum048.exponent
    Elkies28.K28R017.datum046.root Elkies28.K28R017.datum047.root Elkies28.K28R017.datum048.root
    3461 3462 3463
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum046 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum046 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum047 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum047 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum048 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum048 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3463, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134204) =
      [(3461, 2), (3462, 2), (3463, 2)])

/-- Fully split scalar CSR row 134205, above 32911. -/
theorem row_134205 : ordinaryPi (FullData.A.row (134205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 32911) := ⟨Elkies28.K28R017.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134205 : Fin 149155) 32911
    Elkies28.K28R017.datum049.translatedRoot Elkies28.K28R017.datum050.translatedRoot Elkies28.K28R017.datum051.translatedRoot
    Elkies28.K28R017.datum049.exponent Elkies28.K28R017.datum050.exponent Elkies28.K28R017.datum051.exponent
    Elkies28.K28R017.datum049.root Elkies28.K28R017.datum050.root Elkies28.K28R017.datum051.root
    3464 3465 3466
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum049 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum049 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum050 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum050 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum051 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum051 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3466, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134205) =
      [(3464, 2), (3465, 2), (3466, 2)])

/-- Fully split scalar CSR row 134206, above 32941. -/
theorem row_134206 : ordinaryPi (FullData.A.row (134206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 32941) := ⟨Elkies28.K28R017.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134206 : Fin 149155) 32941
    Elkies28.K28R017.datum053.translatedRoot Elkies28.K28R017.datum054.translatedRoot Elkies28.K28R017.datum055.translatedRoot
    Elkies28.K28R017.datum053.exponent Elkies28.K28R017.datum054.exponent Elkies28.K28R017.datum055.exponent
    Elkies28.K28R017.datum053.root Elkies28.K28R017.datum054.root Elkies28.K28R017.datum055.root
    3468 3469 3470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum053 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum053 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum054 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum054 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum055 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum055 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum055 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134206) =
      [(3468, 2), (3469, 2), (3470, 2)])

/-- Fully split scalar CSR row 134207, above 32957. -/
theorem row_134207 : ordinaryPi (FullData.A.row (134207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 32957) := ⟨Elkies28.K28R017.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134207 : Fin 149155) 32957
    Elkies28.K28R017.datum056.translatedRoot Elkies28.K28R017.datum057.translatedRoot Elkies28.K28R017.datum058.translatedRoot
    Elkies28.K28R017.datum056.exponent Elkies28.K28R017.datum057.exponent Elkies28.K28R017.datum058.exponent
    Elkies28.K28R017.datum056.root Elkies28.K28R017.datum057.root Elkies28.K28R017.datum058.root
    3471 3472 3473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum056 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum056 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum057 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum057 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum058 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum058 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134207) =
      [(3471, 2), (3472, 2), (3473, 2)])

/-- Fully split scalar CSR row 134208, above 33071. -/
theorem row_134208 : ordinaryPi (FullData.A.row (134208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33071) := ⟨Elkies28.K28R017.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134208 : Fin 149155) 33071
    Elkies28.K28R017.datum067.translatedRoot Elkies28.K28R017.datum068.translatedRoot Elkies28.K28R017.datum069.translatedRoot
    Elkies28.K28R017.datum067.exponent Elkies28.K28R017.datum068.exponent Elkies28.K28R017.datum069.exponent
    Elkies28.K28R017.datum067.root Elkies28.K28R017.datum068.root Elkies28.K28R017.datum069.root
    3482 3483 3484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum067 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum067 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum068 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum068 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum069 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum069 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134208) =
      [(3482, 2), (3483, 2), (3484, 2)])

/-- Fully split scalar CSR row 134209, above 33091. -/
theorem row_134209 : ordinaryPi (FullData.A.row (134209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33091) := ⟨Elkies28.K28R017.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134209 : Fin 149155) 33091
    Elkies28.K28R017.datum070.translatedRoot Elkies28.K28R017.datum071.translatedRoot Elkies28.K28R017.datum072.translatedRoot
    Elkies28.K28R017.datum070.exponent Elkies28.K28R017.datum071.exponent Elkies28.K28R017.datum072.exponent
    Elkies28.K28R017.datum070.root Elkies28.K28R017.datum071.root Elkies28.K28R017.datum072.root
    3485 3486 3487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum070 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum070 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum071 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum071 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum072 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum072 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum072 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134209) =
      [(3485, 2), (3486, 2), (3487, 2)])

/-- Fully split scalar CSR row 134210, above 33107. -/
theorem row_134210 : ordinaryPi (FullData.A.row (134210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33107) := ⟨Elkies28.K28R017.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134210 : Fin 149155) 33107
    Elkies28.K28R017.datum073.translatedRoot Elkies28.K28R017.datum074.translatedRoot Elkies28.K28R017.datum075.translatedRoot
    Elkies28.K28R017.datum073.exponent Elkies28.K28R017.datum074.exponent Elkies28.K28R017.datum075.exponent
    Elkies28.K28R017.datum073.root Elkies28.K28R017.datum074.root Elkies28.K28R017.datum075.root
    3488 3489 3490
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum073 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum073 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum073 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum074 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum074 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum075 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum075 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3490, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134210) =
      [(3488, 2), (3489, 2), (3490, 2)])

/-- Fully split scalar CSR row 134211, above 33287. -/
theorem row_134211 : ordinaryPi (FullData.A.row (134211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33287) := ⟨Elkies28.K28R017.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134211 : Fin 149155) 33287
    Elkies28.K28R017.datum082.translatedRoot Elkies28.K28R017.datum083.translatedRoot Elkies28.K28R017.datum084.translatedRoot
    Elkies28.K28R017.datum082.exponent Elkies28.K28R017.datum083.exponent Elkies28.K28R017.datum084.exponent
    Elkies28.K28R017.datum082.root Elkies28.K28R017.datum083.root Elkies28.K28R017.datum084.root
    3497 3498 3499
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum082 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum082 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum083 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum083 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum084 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum084 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3499, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134211) =
      [(3497, 2), (3498, 2), (3499, 2)])

/-- Fully split scalar CSR row 134212, above 33289. -/
theorem row_134212 : ordinaryPi (FullData.A.row (134212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33289) := ⟨Elkies28.K28R017.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134212 : Fin 149155) 33289
    Elkies28.K28R017.datum085.translatedRoot Elkies28.K28R017.datum086.translatedRoot Elkies28.K28R017.datum087.translatedRoot
    Elkies28.K28R017.datum085.exponent Elkies28.K28R017.datum086.exponent Elkies28.K28R017.datum087.exponent
    Elkies28.K28R017.datum085.root Elkies28.K28R017.datum086.root Elkies28.K28R017.datum087.root
    3500 3501 3502
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum085 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum085 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum086 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum086 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum087 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum087 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3502, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134212) =
      [(3500, 2), (3501, 2), (3502, 2)])

/-- Fully split scalar CSR row 134213, above 33377. -/
theorem row_134213 : ordinaryPi (FullData.A.row (134213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33377) := ⟨Elkies28.K28R017.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134213 : Fin 149155) 33377
    Elkies28.K28R017.datum095.translatedRoot Elkies28.K28R017.datum096.translatedRoot Elkies28.K28R017.datum097.translatedRoot
    Elkies28.K28R017.datum095.exponent Elkies28.K28R017.datum096.exponent Elkies28.K28R017.datum097.exponent
    Elkies28.K28R017.datum095.root Elkies28.K28R017.datum096.root Elkies28.K28R017.datum097.root
    3510 3511 3512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum095 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum095 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum096 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum096 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum097 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum097 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134213) =
      [(3510, 2), (3511, 2), (3512, 2)])

/-- Fully split scalar CSR row 134214, above 33391. -/
theorem row_134214 : ordinaryPi (FullData.A.row (134214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33391) := ⟨Elkies28.K28R017.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134214 : Fin 149155) 33391
    Elkies28.K28R017.datum098.translatedRoot Elkies28.K28R017.datum099.translatedRoot Elkies28.K28R017.datum100.translatedRoot
    Elkies28.K28R017.datum098.exponent Elkies28.K28R017.datum099.exponent Elkies28.K28R017.datum100.exponent
    Elkies28.K28R017.datum098.root Elkies28.K28R017.datum099.root Elkies28.K28R017.datum100.root
    3513 3514 3515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum098 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum098 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum099 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum099 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum100 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum100 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134214) =
      [(3513, 2), (3514, 2), (3515, 2)])

/-- Fully split scalar CSR row 134215, above 33581. -/
theorem row_134215 : ordinaryPi (FullData.A.row (134215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33581) := ⟨Elkies28.K28R017.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134215 : Fin 149155) 33581
    Elkies28.K28R017.datum112.translatedRoot Elkies28.K28R017.datum113.translatedRoot Elkies28.K28R017.datum114.translatedRoot
    Elkies28.K28R017.datum112.exponent Elkies28.K28R017.datum113.exponent Elkies28.K28R017.datum114.exponent
    Elkies28.K28R017.datum112.root Elkies28.K28R017.datum113.root Elkies28.K28R017.datum114.root
    3527 3528 3529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum112 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum112 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum112 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum113 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum113 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum113 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum114 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum114 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum114 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134215) =
      [(3527, 2), (3528, 2), (3529, 2)])

/-- Fully split scalar CSR row 134216, above 33589. -/
theorem row_134216 : ordinaryPi (FullData.A.row (134216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33589) := ⟨Elkies28.K28R017.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134216 : Fin 149155) 33589
    Elkies28.K28R017.datum115.translatedRoot Elkies28.K28R017.datum116.translatedRoot Elkies28.K28R017.datum117.translatedRoot
    Elkies28.K28R017.datum115.exponent Elkies28.K28R017.datum116.exponent Elkies28.K28R017.datum117.exponent
    Elkies28.K28R017.datum115.root Elkies28.K28R017.datum116.root Elkies28.K28R017.datum117.root
    3530 3531 3532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum115 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum115 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum115 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum116 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum116 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum117 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum117 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134216) =
      [(3530, 2), (3531, 2), (3532, 2)])

/-- Fully split scalar CSR row 134217, above 33599. -/
theorem row_134217 : ordinaryPi (FullData.A.row (134217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33599) := ⟨Elkies28.K28R017.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134217 : Fin 149155) 33599
    Elkies28.K28R017.datum118.translatedRoot Elkies28.K28R017.datum119.translatedRoot Elkies28.K28R017.datum120.translatedRoot
    Elkies28.K28R017.datum118.exponent Elkies28.K28R017.datum119.exponent Elkies28.K28R017.datum120.exponent
    Elkies28.K28R017.datum118.root Elkies28.K28R017.datum119.root Elkies28.K28R017.datum120.root
    3533 3534 3535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum118 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum118 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum119 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum119 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum120 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum120 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134217) =
      [(3533, 2), (3534, 2), (3535, 2)])

/-- Fully split scalar CSR row 134218, above 33613. -/
theorem row_134218 : ordinaryPi (FullData.A.row (134218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33613) := ⟨Elkies28.K28R017.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134218 : Fin 149155) 33613
    Elkies28.K28R017.datum122.translatedRoot Elkies28.K28R017.datum123.translatedRoot Elkies28.K28R017.datum124.translatedRoot
    Elkies28.K28R017.datum122.exponent Elkies28.K28R017.datum123.exponent Elkies28.K28R017.datum124.exponent
    Elkies28.K28R017.datum122.root Elkies28.K28R017.datum123.root Elkies28.K28R017.datum124.root
    3537 3538 3539
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum122 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum122 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum123 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum123 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum124 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum124 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3539, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134218) =
      [(3537, 2), (3538, 2), (3539, 2)])

/-- Fully split scalar CSR row 134219, above 33617. -/
theorem row_134219 : ordinaryPi (FullData.A.row (134219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33617) := ⟨Elkies28.K28R017.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134219 : Fin 149155) 33617
    Elkies28.K28R017.datum125.translatedRoot Elkies28.K28R017.datum126.translatedRoot Elkies28.K28R017.datum127.translatedRoot
    Elkies28.K28R017.datum125.exponent Elkies28.K28R017.datum126.exponent Elkies28.K28R017.datum127.exponent
    Elkies28.K28R017.datum125.root Elkies28.K28R017.datum126.root Elkies28.K28R017.datum127.root
    3540 3541 3542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum125 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum125 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum126 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum126 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum127 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum127 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134219) =
      [(3540, 2), (3541, 2), (3542, 2)])

/-- Fully split scalar CSR row 134220, above 33629. -/
theorem row_134220 : ordinaryPi (FullData.A.row (134220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33629) := ⟨Elkies28.K28R017.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134220 : Fin 149155) 33629
    Elkies28.K28R017.datum130.translatedRoot Elkies28.K28R017.datum131.translatedRoot Elkies28.K28R017.datum132.translatedRoot
    Elkies28.K28R017.datum130.exponent Elkies28.K28R017.datum131.exponent Elkies28.K28R017.datum132.exponent
    Elkies28.K28R017.datum130.root Elkies28.K28R017.datum131.root Elkies28.K28R017.datum132.root
    3545 3546 3547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum130 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum130 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum131 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum131 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum132 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum132 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134220) =
      [(3545, 2), (3546, 2), (3547, 2)])

/-- Fully split scalar CSR row 134221, above 33767. -/
theorem row_134221 : ordinaryPi (FullData.A.row (134221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33767) := ⟨Elkies28.K28R017.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134221 : Fin 149155) 33767
    Elkies28.K28R017.datum143.translatedRoot Elkies28.K28R017.datum144.translatedRoot Elkies28.K28R017.datum145.translatedRoot
    Elkies28.K28R017.datum143.exponent Elkies28.K28R017.datum144.exponent Elkies28.K28R017.datum145.exponent
    Elkies28.K28R017.datum143.root Elkies28.K28R017.datum144.root Elkies28.K28R017.datum145.root
    3558 3559 3560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum143 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum143 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum144 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum144 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum145 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum145 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134221) =
      [(3558, 2), (3559, 2), (3560, 2)])

/-- Fully split scalar CSR row 134222, above 33809. -/
theorem row_134222 : ordinaryPi (FullData.A.row (134222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33809) := ⟨Elkies28.K28R017.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134222 : Fin 149155) 33809
    Elkies28.K28R017.datum148.translatedRoot Elkies28.K28R017.datum149.translatedRoot Elkies28.K28R017.datum150.translatedRoot
    Elkies28.K28R017.datum148.exponent Elkies28.K28R017.datum149.exponent Elkies28.K28R017.datum150.exponent
    Elkies28.K28R017.datum148.root Elkies28.K28R017.datum149.root Elkies28.K28R017.datum150.root
    3563 3564 3565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum148 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum148 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum149 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum149 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum150 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum150 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134222) =
      [(3563, 2), (3564, 2), (3565, 2)])

/-- Fully split scalar CSR row 134223, above 33871. -/
theorem row_134223 : ordinaryPi (FullData.A.row (134223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33871) := ⟨Elkies28.K28R017.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134223 : Fin 149155) 33871
    Elkies28.K28R017.datum155.translatedRoot Elkies28.K28R017.datum156.translatedRoot Elkies28.K28R017.datum157.translatedRoot
    Elkies28.K28R017.datum155.exponent Elkies28.K28R017.datum156.exponent Elkies28.K28R017.datum157.exponent
    Elkies28.K28R017.datum155.root Elkies28.K28R017.datum156.root Elkies28.K28R017.datum157.root
    3570 3571 3572
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum155 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum155 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum155 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum156 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum156 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum157 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum157 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3572, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134223) =
      [(3570, 2), (3571, 2), (3572, 2)])

/-- Fully split scalar CSR row 134224, above 33937. -/
theorem row_134224 : ordinaryPi (FullData.A.row (134224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33937) := ⟨Elkies28.K28R017.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134224 : Fin 149155) 33937
    Elkies28.K28R017.datum162.translatedRoot Elkies28.K28R017.datum163.translatedRoot Elkies28.K28R017.datum164.translatedRoot
    Elkies28.K28R017.datum162.exponent Elkies28.K28R017.datum163.exponent Elkies28.K28R017.datum164.exponent
    Elkies28.K28R017.datum162.root Elkies28.K28R017.datum163.root Elkies28.K28R017.datum164.root
    3577 3578 3579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum162 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum162 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum163 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum163 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum164 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum164 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134224) =
      [(3577, 2), (3578, 2), (3579, 2)])

/-- Fully split scalar CSR row 134225, above 33967. -/
theorem row_134225 : ordinaryPi (FullData.A.row (134225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33967) := ⟨Elkies28.K28R017.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134225 : Fin 149155) 33967
    Elkies28.K28R017.datum167.translatedRoot Elkies28.K28R017.datum168.translatedRoot Elkies28.K28R017.datum169.translatedRoot
    Elkies28.K28R017.datum167.exponent Elkies28.K28R017.datum168.exponent Elkies28.K28R017.datum169.exponent
    Elkies28.K28R017.datum167.root Elkies28.K28R017.datum168.root Elkies28.K28R017.datum169.root
    3582 3583 3584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum167 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum167 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum168 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum168 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum169 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum169 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134225) =
      [(3582, 2), (3583, 2), (3584, 2)])

/-- Fully split scalar CSR row 134226, above 33997. -/
theorem row_134226 : ordinaryPi (FullData.A.row (134226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 33997) := ⟨Elkies28.K28R017.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134226 : Fin 149155) 33997
    Elkies28.K28R017.datum170.translatedRoot Elkies28.K28R017.datum171.translatedRoot Elkies28.K28R017.datum172.translatedRoot
    Elkies28.K28R017.datum170.exponent Elkies28.K28R017.datum171.exponent Elkies28.K28R017.datum172.exponent
    Elkies28.K28R017.datum170.root Elkies28.K28R017.datum171.root Elkies28.K28R017.datum172.root
    3585 3586 3587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum170 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum170 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum171 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum171 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum172 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum172 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134226) =
      [(3585, 2), (3586, 2), (3587, 2)])

/-- Fully split scalar CSR row 134227, above 34171. -/
theorem row_134227 : ordinaryPi (FullData.A.row (134227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34171) := ⟨Elkies28.K28R017.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134227 : Fin 149155) 34171
    Elkies28.K28R017.datum179.translatedRoot Elkies28.K28R017.datum180.translatedRoot Elkies28.K28R017.datum181.translatedRoot
    Elkies28.K28R017.datum179.exponent Elkies28.K28R017.datum180.exponent Elkies28.K28R017.datum181.exponent
    Elkies28.K28R017.datum179.root Elkies28.K28R017.datum180.root Elkies28.K28R017.datum181.root
    3594 3595 3596
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum179 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum179 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum179 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum180 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum180 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum181 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum181 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3596, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134227) =
      [(3594, 2), (3595, 2), (3596, 2)])

/-- Fully split scalar CSR row 134228, above 34217. -/
theorem row_134228 : ordinaryPi (FullData.A.row (134228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34217) := ⟨Elkies28.K28R017.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134228 : Fin 149155) 34217
    Elkies28.K28R017.datum184.translatedRoot Elkies28.K28R017.datum185.translatedRoot Elkies28.K28R017.datum186.translatedRoot
    Elkies28.K28R017.datum184.exponent Elkies28.K28R017.datum185.exponent Elkies28.K28R017.datum186.exponent
    Elkies28.K28R017.datum184.root Elkies28.K28R017.datum185.root Elkies28.K28R017.datum186.root
    3599 3600 3601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum184 ∈ Elkies28.K28C017.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum184 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum185 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum185 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum186 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum186 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134228) =
      [(3599, 2), (3600, 2), (3601, 2)])

/-- Fully split scalar CSR row 134229, above 34231. -/
theorem row_134229 : ordinaryPi (FullData.A.row (134229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34231) := ⟨Elkies28.K28R017.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134229 : Fin 149155) 34231
    Elkies28.K28R017.datum187.translatedRoot Elkies28.K28R017.datum188.translatedRoot Elkies28.K28R017.datum189.translatedRoot
    Elkies28.K28R017.datum187.exponent Elkies28.K28R017.datum188.exponent Elkies28.K28R017.datum189.exponent
    Elkies28.K28R017.datum187.root Elkies28.K28R017.datum188.root Elkies28.K28R017.datum189.root
    3602 3603 3604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum187 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum187 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum188 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum188 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum189 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum189 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134229) =
      [(3602, 2), (3603, 2), (3604, 2)])

/-- Fully split scalar CSR row 134230, above 34253. -/
theorem row_134230 : ordinaryPi (FullData.A.row (134230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34253) := ⟨Elkies28.K28R017.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134230 : Fin 149155) 34253
    Elkies28.K28R017.datum190.translatedRoot Elkies28.K28R017.datum191.translatedRoot Elkies28.K28R017.datum192.translatedRoot
    Elkies28.K28R017.datum190.exponent Elkies28.K28R017.datum191.exponent Elkies28.K28R017.datum192.exponent
    Elkies28.K28R017.datum190.root Elkies28.K28R017.datum191.root Elkies28.K28R017.datum192.root
    3605 3606 3607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum190 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum190 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum191 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum191 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum192 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum192 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134230) =
      [(3605, 2), (3606, 2), (3607, 2)])

/-- Fully split scalar CSR row 134231, above 34273. -/
theorem row_134231 : ordinaryPi (FullData.A.row (134231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34273) := ⟨Elkies28.K28R017.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134231 : Fin 149155) 34273
    Elkies28.K28R017.datum195.translatedRoot Elkies28.K28R017.datum196.translatedRoot Elkies28.K28R017.datum197.translatedRoot
    Elkies28.K28R017.datum195.exponent Elkies28.K28R017.datum196.exponent Elkies28.K28R017.datum197.exponent
    Elkies28.K28R017.datum195.root Elkies28.K28R017.datum196.root Elkies28.K28R017.datum197.root
    3610 3611 3612
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum195 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum195 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum196 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum196 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum197 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum197 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3612, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134231) =
      [(3610, 2), (3611, 2), (3612, 2)])

/-- Fully split scalar CSR row 134232, above 34283. -/
theorem row_134232 : ordinaryPi (FullData.A.row (134232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34283) := ⟨Elkies28.K28R017.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134232 : Fin 149155) 34283
    Elkies28.K28R017.datum198.translatedRoot Elkies28.K28R017.datum199.translatedRoot Elkies28.K28R018.datum000.translatedRoot
    Elkies28.K28R017.datum198.exponent Elkies28.K28R017.datum199.exponent Elkies28.K28R018.datum000.exponent
    Elkies28.K28R017.datum198.root Elkies28.K28R017.datum199.root Elkies28.K28R018.datum000.root
    3613 3614 3615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum198 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum198 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum199 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum199 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum000 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum000 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134232) =
      [(3613, 2), (3614, 2), (3615, 2)])

/-- Fully split scalar CSR row 134233, above 34313. -/
theorem row_134233 : ordinaryPi (FullData.A.row (134233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34313) := ⟨Elkies28.K28R018.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134233 : Fin 149155) 34313
    Elkies28.K28R018.datum002.translatedRoot Elkies28.K28R018.datum003.translatedRoot Elkies28.K28R018.datum004.translatedRoot
    Elkies28.K28R018.datum002.exponent Elkies28.K28R018.datum003.exponent Elkies28.K28R018.datum004.exponent
    Elkies28.K28R018.datum002.root Elkies28.K28R018.datum003.root Elkies28.K28R018.datum004.root
    3617 3618 3619
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum002 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum002 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum003 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum003 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum004 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum004 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3619, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134233) =
      [(3617, 2), (3618, 2), (3619, 2)])

/-- Fully split scalar CSR row 134234, above 34319. -/
theorem row_134234 : ordinaryPi (FullData.A.row (134234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34319) := ⟨Elkies28.K28R018.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134234 : Fin 149155) 34319
    Elkies28.K28R018.datum005.translatedRoot Elkies28.K28R018.datum006.translatedRoot Elkies28.K28R018.datum007.translatedRoot
    Elkies28.K28R018.datum005.exponent Elkies28.K28R018.datum006.exponent Elkies28.K28R018.datum007.exponent
    Elkies28.K28R018.datum005.root Elkies28.K28R018.datum006.root Elkies28.K28R018.datum007.root
    3620 3621 3622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum005 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum005 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum006 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum006 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum006 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum007 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum007 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134234) =
      [(3620, 2), (3621, 2), (3622, 2)])

/-- Fully split scalar CSR row 134235, above 34351. -/
theorem row_134235 : ordinaryPi (FullData.A.row (134235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34351) := ⟨Elkies28.K28R018.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134235 : Fin 149155) 34351
    Elkies28.K28R018.datum008.translatedRoot Elkies28.K28R018.datum009.translatedRoot Elkies28.K28R018.datum010.translatedRoot
    Elkies28.K28R018.datum008.exponent Elkies28.K28R018.datum009.exponent Elkies28.K28R018.datum010.exponent
    Elkies28.K28R018.datum008.root Elkies28.K28R018.datum009.root Elkies28.K28R018.datum010.root
    3623 3624 3625
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum008 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum008 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum009 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum009 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum010 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum010 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3625, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134235) =
      [(3623, 2), (3624, 2), (3625, 2)])

/-- Fully split scalar CSR row 134236, above 34367. -/
theorem row_134236 : ordinaryPi (FullData.A.row (134236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34367) := ⟨Elkies28.K28R018.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134236 : Fin 149155) 34367
    Elkies28.K28R018.datum012.translatedRoot Elkies28.K28R018.datum013.translatedRoot Elkies28.K28R018.datum014.translatedRoot
    Elkies28.K28R018.datum012.exponent Elkies28.K28R018.datum013.exponent Elkies28.K28R018.datum014.exponent
    Elkies28.K28R018.datum012.root Elkies28.K28R018.datum013.root Elkies28.K28R018.datum014.root
    3627 3628 3629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum012 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum012 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum013 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum013 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum014 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum014 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134236) =
      [(3627, 2), (3628, 2), (3629, 2)])

/-- Fully split scalar CSR row 134237, above 34457. -/
theorem row_134237 : ordinaryPi (FullData.A.row (134237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34457) := ⟨Elkies28.K28R018.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134237 : Fin 149155) 34457
    Elkies28.K28R018.datum017.translatedRoot Elkies28.K28R018.datum018.translatedRoot Elkies28.K28R018.datum019.translatedRoot
    Elkies28.K28R018.datum017.exponent Elkies28.K28R018.datum018.exponent Elkies28.K28R018.datum019.exponent
    Elkies28.K28R018.datum017.root Elkies28.K28R018.datum018.root Elkies28.K28R018.datum019.root
    3632 3633 3634
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum017 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum017 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum018 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum018 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum019 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum019 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum019 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3634, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134237) =
      [(3632, 2), (3633, 2), (3634, 2)])

/-- Fully split scalar CSR row 134238, above 34501. -/
theorem row_134238 : ordinaryPi (FullData.A.row (134238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34501) := ⟨Elkies28.K28R018.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134238 : Fin 149155) 34501
    Elkies28.K28R018.datum023.translatedRoot Elkies28.K28R018.datum024.translatedRoot Elkies28.K28R018.datum025.translatedRoot
    Elkies28.K28R018.datum023.exponent Elkies28.K28R018.datum024.exponent Elkies28.K28R018.datum025.exponent
    Elkies28.K28R018.datum023.root Elkies28.K28R018.datum024.root Elkies28.K28R018.datum025.root
    3638 3639 3640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum023 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum023 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum024 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum024 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum024 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum025 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum025 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134238) =
      [(3638, 2), (3639, 2), (3640, 2)])

/-- Fully split scalar CSR row 134239, above 34549. -/
theorem row_134239 : ordinaryPi (FullData.A.row (134239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34549) := ⟨Elkies28.K28R018.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134239 : Fin 149155) 34549
    Elkies28.K28R018.datum028.translatedRoot Elkies28.K28R018.datum029.translatedRoot Elkies28.K28R018.datum030.translatedRoot
    Elkies28.K28R018.datum028.exponent Elkies28.K28R018.datum029.exponent Elkies28.K28R018.datum030.exponent
    Elkies28.K28R018.datum028.root Elkies28.K28R018.datum029.root Elkies28.K28R018.datum030.root
    3643 3644 3645
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum028 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum028 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum029 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum029 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum030 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum030 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3645, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134239) =
      [(3643, 2), (3644, 2), (3645, 2)])

/-- Fully split scalar CSR row 134240, above 34603. -/
theorem row_134240 : ordinaryPi (FullData.A.row (134240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34603) := ⟨Elkies28.K28R018.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134240 : Fin 149155) 34603
    Elkies28.K28R018.datum034.translatedRoot Elkies28.K28R018.datum035.translatedRoot Elkies28.K28R018.datum036.translatedRoot
    Elkies28.K28R018.datum034.exponent Elkies28.K28R018.datum035.exponent Elkies28.K28R018.datum036.exponent
    Elkies28.K28R018.datum034.root Elkies28.K28R018.datum035.root Elkies28.K28R018.datum036.root
    3649 3650 3651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum034 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum034 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum035 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum035 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum036 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum036 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134240) =
      [(3649, 2), (3650, 2), (3651, 2)])

/-- Fully split scalar CSR row 134241, above 34721. -/
theorem row_134241 : ordinaryPi (FullData.A.row (134241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34721) := ⟨Elkies28.K28R018.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134241 : Fin 149155) 34721
    Elkies28.K28R018.datum043.translatedRoot Elkies28.K28R018.datum044.translatedRoot Elkies28.K28R018.datum045.translatedRoot
    Elkies28.K28R018.datum043.exponent Elkies28.K28R018.datum044.exponent Elkies28.K28R018.datum045.exponent
    Elkies28.K28R018.datum043.root Elkies28.K28R018.datum044.root Elkies28.K28R018.datum045.root
    3658 3659 3660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum043 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum043 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum044 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum044 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum045 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum045 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134241) =
      [(3658, 2), (3659, 2), (3660, 2)])

/-- Fully split scalar CSR row 134242, above 34729. -/
theorem row_134242 : ordinaryPi (FullData.A.row (134242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34729) := ⟨Elkies28.K28R018.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134242 : Fin 149155) 34729
    Elkies28.K28R018.datum046.translatedRoot Elkies28.K28R018.datum047.translatedRoot Elkies28.K28R018.datum048.translatedRoot
    Elkies28.K28R018.datum046.exponent Elkies28.K28R018.datum047.exponent Elkies28.K28R018.datum048.exponent
    Elkies28.K28R018.datum046.root Elkies28.K28R018.datum047.root Elkies28.K28R018.datum048.root
    3661 3662 3663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum046 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum046 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum047 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum047 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum048 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum048 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum048 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134242) =
      [(3661, 2), (3662, 2), (3663, 2)])

/-- Fully split scalar CSR row 134243, above 34747. -/
theorem row_134243 : ordinaryPi (FullData.A.row (134243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34747) := ⟨Elkies28.K28R018.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134243 : Fin 149155) 34747
    Elkies28.K28R018.datum049.translatedRoot Elkies28.K28R018.datum050.translatedRoot Elkies28.K28R018.datum051.translatedRoot
    Elkies28.K28R018.datum049.exponent Elkies28.K28R018.datum050.exponent Elkies28.K28R018.datum051.exponent
    Elkies28.K28R018.datum049.root Elkies28.K28R018.datum050.root Elkies28.K28R018.datum051.root
    3664 3665 3666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum049 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum049 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum049 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum050 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum050 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum050 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum051 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum051 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134243) =
      [(3664, 2), (3665, 2), (3666, 2)])

/-- Fully split scalar CSR row 134244, above 34759. -/
theorem row_134244 : ordinaryPi (FullData.A.row (134244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 34759) := ⟨Elkies28.K28R018.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (134244 : Fin 149155) 34759
    Elkies28.K28R018.datum052.translatedRoot Elkies28.K28R018.datum053.translatedRoot Elkies28.K28R018.datum054.translatedRoot
    Elkies28.K28R018.datum052.exponent Elkies28.K28R018.datum053.exponent Elkies28.K28R018.datum054.exponent
    Elkies28.K28R018.datum052.root Elkies28.K28R018.datum053.root Elkies28.K28R018.datum054.root
    3667 3668 3669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum052 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum052 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum053 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum053 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum054 ∈ Elkies28.K28C018.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum054 ∈ Elkies28.K28T00N002.rawData := by
        rw [Elkies28.K28T00N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum054 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨3669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 134244) =
      [(3667, 2), (3668, 2), (3669, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
