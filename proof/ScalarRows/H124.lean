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
/-- Fully split scalar CSR row 146046, above 941771. -/
theorem row_146046 : ordinaryPi (FullData.A.row (146046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 941771) := ⟨Elkies28.K28Z026.datum838.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146046 : Fin 149155) 941771
    Elkies28.K28Z026.datum838.translatedRoot Elkies28.K28Z026.datum839.translatedRoot Elkies28.K28Z026.datum840.translatedRoot
    Elkies28.K28Z026.datum838.exponent Elkies28.K28Z026.datum839.exponent Elkies28.K28Z026.datum840.exponent
    Elkies28.K28Z026.datum838.root Elkies28.K28Z026.datum839.root Elkies28.K28Z026.datum840.root
    74255 74256 74257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum838 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum838 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum838 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum839 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum839 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum839 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum840 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum840 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum840 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146046) =
      [(74255, 2), (74256, 2), (74257, 2)])

/-- Fully split scalar CSR row 146047, above 941813. -/
theorem row_146047 : ordinaryPi (FullData.A.row (146047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 941813) := ⟨Elkies28.K28Z026.datum842.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146047 : Fin 149155) 941813
    Elkies28.K28Z026.datum842.translatedRoot Elkies28.K28Z026.datum843.translatedRoot Elkies28.K28Z026.datum844.translatedRoot
    Elkies28.K28Z026.datum842.exponent Elkies28.K28Z026.datum843.exponent Elkies28.K28Z026.datum844.exponent
    Elkies28.K28Z026.datum842.root Elkies28.K28Z026.datum843.root Elkies28.K28Z026.datum844.root
    74259 74260 74261
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum842 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum842 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum842 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum843 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum843 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum843 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum844 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum844 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum844 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74261, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146047) =
      [(74259, 2), (74260, 2), (74261, 2)])

/-- Fully split scalar CSR row 146048, above 941839. -/
theorem row_146048 : ordinaryPi (FullData.A.row (146048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 941839) := ⟨Elkies28.K28Z026.datum845.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146048 : Fin 149155) 941839
    Elkies28.K28Z026.datum845.translatedRoot Elkies28.K28Z026.datum846.translatedRoot Elkies28.K28Z026.datum847.translatedRoot
    Elkies28.K28Z026.datum845.exponent Elkies28.K28Z026.datum846.exponent Elkies28.K28Z026.datum847.exponent
    Elkies28.K28Z026.datum845.root Elkies28.K28Z026.datum846.root Elkies28.K28Z026.datum847.root
    74262 74263 74264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum845 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum845 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum845 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum846 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum846 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum846 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum847 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum847 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum847 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146048) =
      [(74262, 2), (74263, 2), (74264, 2)])

/-- Fully split scalar CSR row 146049, above 942037. -/
theorem row_146049 : ordinaryPi (FullData.A.row (146049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 942037) := ⟨Elkies28.K28Z026.datum856.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146049 : Fin 149155) 942037
    Elkies28.K28Z026.datum856.translatedRoot Elkies28.K28Z026.datum857.translatedRoot Elkies28.K28Z026.datum858.translatedRoot
    Elkies28.K28Z026.datum856.exponent Elkies28.K28Z026.datum857.exponent Elkies28.K28Z026.datum858.exponent
    Elkies28.K28Z026.datum856.root Elkies28.K28Z026.datum857.root Elkies28.K28Z026.datum858.root
    74273 74274 74275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum856 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum856 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum856 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum857 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum857 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum857 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum858 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum858 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum858 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146049) =
      [(74273, 2), (74274, 2), (74275, 2)])

/-- Fully split scalar CSR row 146050, above 942061. -/
theorem row_146050 : ordinaryPi (FullData.A.row (146050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 942061) := ⟨Elkies28.K28Z026.datum861.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146050 : Fin 149155) 942061
    Elkies28.K28Z026.datum861.translatedRoot Elkies28.K28Z026.datum862.translatedRoot Elkies28.K28Z026.datum863.translatedRoot
    Elkies28.K28Z026.datum861.exponent Elkies28.K28Z026.datum862.exponent Elkies28.K28Z026.datum863.exponent
    Elkies28.K28Z026.datum861.root Elkies28.K28Z026.datum862.root Elkies28.K28Z026.datum863.root
    74278 74279 74280
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum861 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum861 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum861 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum862 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum862 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum862 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum863 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum863 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum863 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74280, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146050) =
      [(74278, 2), (74279, 2), (74280, 2)])

/-- Fully split scalar CSR row 146051, above 942199. -/
theorem row_146051 : ordinaryPi (FullData.A.row (146051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 942199) := ⟨Elkies28.K28Z026.datum869.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146051 : Fin 149155) 942199
    Elkies28.K28Z026.datum869.translatedRoot Elkies28.K28Z026.datum870.translatedRoot Elkies28.K28Z026.datum871.translatedRoot
    Elkies28.K28Z026.datum869.exponent Elkies28.K28Z026.datum870.exponent Elkies28.K28Z026.datum871.exponent
    Elkies28.K28Z026.datum869.root Elkies28.K28Z026.datum870.root Elkies28.K28Z026.datum871.root
    74286 74287 74288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum869 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum869 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum869 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum870 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum870 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum870 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum871 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum871 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum871 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146051) =
      [(74286, 2), (74287, 2), (74288, 2)])

/-- Fully split scalar CSR row 146052, above 942217. -/
theorem row_146052 : ordinaryPi (FullData.A.row (146052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 942217) := ⟨Elkies28.K28Z026.datum872.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146052 : Fin 149155) 942217
    Elkies28.K28Z026.datum872.translatedRoot Elkies28.K28Z026.datum873.translatedRoot Elkies28.K28Z026.datum874.translatedRoot
    Elkies28.K28Z026.datum872.exponent Elkies28.K28Z026.datum873.exponent Elkies28.K28Z026.datum874.exponent
    Elkies28.K28Z026.datum872.root Elkies28.K28Z026.datum873.root Elkies28.K28Z026.datum874.root
    74289 74290 74291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum872 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum872 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum872 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum873 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum873 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum873 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum874 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum874 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum874 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146052) =
      [(74289, 2), (74290, 2), (74291, 2)])

/-- Fully split scalar CSR row 146053, above 942257. -/
theorem row_146053 : ordinaryPi (FullData.A.row (146053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 942257) := ⟨Elkies28.K28Z026.datum876.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146053 : Fin 149155) 942257
    Elkies28.K28Z026.datum876.translatedRoot Elkies28.K28Z026.datum877.translatedRoot Elkies28.K28Z026.datum878.translatedRoot
    Elkies28.K28Z026.datum876.exponent Elkies28.K28Z026.datum877.exponent Elkies28.K28Z026.datum878.exponent
    Elkies28.K28Z026.datum876.root Elkies28.K28Z026.datum877.root Elkies28.K28Z026.datum878.root
    74293 74294 74295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum876 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum876 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum876 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum877 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum877 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum877 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum878 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum878 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum878 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146053) =
      [(74293, 2), (74294, 2), (74295, 2)])

/-- Fully split scalar CSR row 146054, above 942301. -/
theorem row_146054 : ordinaryPi (FullData.A.row (146054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 942301) := ⟨Elkies28.K28Z026.datum879.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146054 : Fin 149155) 942301
    Elkies28.K28Z026.datum879.translatedRoot Elkies28.K28Z026.datum880.translatedRoot Elkies28.K28Z026.datum881.translatedRoot
    Elkies28.K28Z026.datum879.exponent Elkies28.K28Z026.datum880.exponent Elkies28.K28Z026.datum881.exponent
    Elkies28.K28Z026.datum879.root Elkies28.K28Z026.datum880.root Elkies28.K28Z026.datum881.root
    74296 74297 74298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum879 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum879 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum879 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum880 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum880 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum880 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum881 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum881 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum881 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146054) =
      [(74296, 2), (74297, 2), (74298, 2)])

/-- Fully split scalar CSR row 146055, above 942371. -/
theorem row_146055 : ordinaryPi (FullData.A.row (146055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 942371) := ⟨Elkies28.K28Z026.datum886.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146055 : Fin 149155) 942371
    Elkies28.K28Z026.datum886.translatedRoot Elkies28.K28Z026.datum887.translatedRoot Elkies28.K28Z026.datum888.translatedRoot
    Elkies28.K28Z026.datum886.exponent Elkies28.K28Z026.datum887.exponent Elkies28.K28Z026.datum888.exponent
    Elkies28.K28Z026.datum886.root Elkies28.K28Z026.datum887.root Elkies28.K28Z026.datum888.root
    74303 74304 74305
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum886 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum886 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum886 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum887 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum887 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum887 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum888 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum888 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum888 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74305, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146055) =
      [(74303, 2), (74304, 2), (74305, 2)])

/-- Fully split scalar CSR row 146056, above 942479. -/
theorem row_146056 : ordinaryPi (FullData.A.row (146056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 942479) := ⟨Elkies28.K28Z026.datum893.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146056 : Fin 149155) 942479
    Elkies28.K28Z026.datum893.translatedRoot Elkies28.K28Z026.datum894.translatedRoot Elkies28.K28Z026.datum895.translatedRoot
    Elkies28.K28Z026.datum893.exponent Elkies28.K28Z026.datum894.exponent Elkies28.K28Z026.datum895.exponent
    Elkies28.K28Z026.datum893.root Elkies28.K28Z026.datum894.root Elkies28.K28Z026.datum895.root
    74310 74311 74312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum893 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum893 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum893 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum894 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum894 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum894 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum895 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum895 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum895 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146056) =
      [(74310, 2), (74311, 2), (74312, 2)])

/-- Fully split scalar CSR row 146057, above 942509. -/
theorem row_146057 : ordinaryPi (FullData.A.row (146057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 942509) := ⟨Elkies28.K28Z026.datum896.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146057 : Fin 149155) 942509
    Elkies28.K28Z026.datum896.translatedRoot Elkies28.K28Z026.datum897.translatedRoot Elkies28.K28Z026.datum898.translatedRoot
    Elkies28.K28Z026.datum896.exponent Elkies28.K28Z026.datum897.exponent Elkies28.K28Z026.datum898.exponent
    Elkies28.K28Z026.datum896.root Elkies28.K28Z026.datum897.root Elkies28.K28Z026.datum898.root
    74313 74314 74315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum896 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum896 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum896 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum897 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum897 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum897 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum898 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum898 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum898 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146057) =
      [(74313, 2), (74314, 2), (74315, 2)])

/-- Fully split scalar CSR row 146058, above 942661. -/
theorem row_146058 : ordinaryPi (FullData.A.row (146058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 942661) := ⟨Elkies28.K28Z026.datum902.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146058 : Fin 149155) 942661
    Elkies28.K28Z026.datum902.translatedRoot Elkies28.K28Z026.datum903.translatedRoot Elkies28.K28Z026.datum904.translatedRoot
    Elkies28.K28Z026.datum902.exponent Elkies28.K28Z026.datum903.exponent Elkies28.K28Z026.datum904.exponent
    Elkies28.K28Z026.datum902.root Elkies28.K28Z026.datum903.root Elkies28.K28Z026.datum904.root
    74319 74320 74321
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum902 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum902 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum902 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum903 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum903 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum903 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum904 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum904 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum904 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74321, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146058) =
      [(74319, 2), (74320, 2), (74321, 2)])

/-- Fully split scalar CSR row 146059, above 942691. -/
theorem row_146059 : ordinaryPi (FullData.A.row (146059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 942691) := ⟨Elkies28.K28Z026.datum905.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146059 : Fin 149155) 942691
    Elkies28.K28Z026.datum905.translatedRoot Elkies28.K28Z026.datum906.translatedRoot Elkies28.K28Z026.datum907.translatedRoot
    Elkies28.K28Z026.datum905.exponent Elkies28.K28Z026.datum906.exponent Elkies28.K28Z026.datum907.exponent
    Elkies28.K28Z026.datum905.root Elkies28.K28Z026.datum906.root Elkies28.K28Z026.datum907.root
    74322 74323 74324
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum905 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum905 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum905 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum906 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum906 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum906 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum907 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum907 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum907 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74324, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146059) =
      [(74322, 2), (74323, 2), (74324, 2)])

/-- Fully split scalar CSR row 146060, above 942763. -/
theorem row_146060 : ordinaryPi (FullData.A.row (146060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 942763) := ⟨Elkies28.K28Z026.datum912.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146060 : Fin 149155) 942763
    Elkies28.K28Z026.datum912.translatedRoot Elkies28.K28Z026.datum913.translatedRoot Elkies28.K28Z026.datum914.translatedRoot
    Elkies28.K28Z026.datum912.exponent Elkies28.K28Z026.datum913.exponent Elkies28.K28Z026.datum914.exponent
    Elkies28.K28Z026.datum912.root Elkies28.K28Z026.datum913.root Elkies28.K28Z026.datum914.root
    74329 74330 74331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum912 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum912 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum912 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum913 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum913 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum913 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum914 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum914 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum914 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146060) =
      [(74329, 2), (74330, 2), (74331, 2)])

/-- Fully split scalar CSR row 146061, above 942787. -/
theorem row_146061 : ordinaryPi (FullData.A.row (146061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 942787) := ⟨Elkies28.K28Z026.datum916.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146061 : Fin 149155) 942787
    Elkies28.K28Z026.datum916.translatedRoot Elkies28.K28Z026.datum917.translatedRoot Elkies28.K28Z026.datum918.translatedRoot
    Elkies28.K28Z026.datum916.exponent Elkies28.K28Z026.datum917.exponent Elkies28.K28Z026.datum918.exponent
    Elkies28.K28Z026.datum916.root Elkies28.K28Z026.datum917.root Elkies28.K28Z026.datum918.root
    74333 74334 74335
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum916 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum916 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum916 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum917 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum917 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum917 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum918 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum918 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum918 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74335, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146061) =
      [(74333, 2), (74334, 2), (74335, 2)])

/-- Fully split scalar CSR row 146062, above 943009. -/
theorem row_146062 : ordinaryPi (FullData.A.row (146062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 943009) := ⟨Elkies28.K28Z026.datum927.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146062 : Fin 149155) 943009
    Elkies28.K28Z026.datum927.translatedRoot Elkies28.K28Z026.datum928.translatedRoot Elkies28.K28Z026.datum929.translatedRoot
    Elkies28.K28Z026.datum927.exponent Elkies28.K28Z026.datum928.exponent Elkies28.K28Z026.datum929.exponent
    Elkies28.K28Z026.datum927.root Elkies28.K28Z026.datum928.root Elkies28.K28Z026.datum929.root
    74344 74345 74346
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum927 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum927 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum927 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum928 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum928 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum928 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum929 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum929 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum929 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74346, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146062) =
      [(74344, 2), (74345, 2), (74346, 2)])

/-- Fully split scalar CSR row 146063, above 943031. -/
theorem row_146063 : ordinaryPi (FullData.A.row (146063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 943031) := ⟨Elkies28.K28Z026.datum931.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146063 : Fin 149155) 943031
    Elkies28.K28Z026.datum931.translatedRoot Elkies28.K28Z026.datum932.translatedRoot Elkies28.K28Z026.datum933.translatedRoot
    Elkies28.K28Z026.datum931.exponent Elkies28.K28Z026.datum932.exponent Elkies28.K28Z026.datum933.exponent
    Elkies28.K28Z026.datum931.root Elkies28.K28Z026.datum932.root Elkies28.K28Z026.datum933.root
    74348 74349 74350
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum931 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum931 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum931 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum932 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum932 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum932 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum933 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum933 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum933 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74350, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146063) =
      [(74348, 2), (74349, 2), (74350, 2)])

/-- Fully split scalar CSR row 146064, above 943213. -/
theorem row_146064 : ordinaryPi (FullData.A.row (146064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 943213) := ⟨Elkies28.K28Z026.datum940.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146064 : Fin 149155) 943213
    Elkies28.K28Z026.datum940.translatedRoot Elkies28.K28Z026.datum941.translatedRoot Elkies28.K28Z026.datum942.translatedRoot
    Elkies28.K28Z026.datum940.exponent Elkies28.K28Z026.datum941.exponent Elkies28.K28Z026.datum942.exponent
    Elkies28.K28Z026.datum940.root Elkies28.K28Z026.datum941.root Elkies28.K28Z026.datum942.root
    74357 74358 74359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum940 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum940 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum940 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum941 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum941 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum941 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum942 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum942 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum942 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146064) =
      [(74357, 2), (74358, 2), (74359, 2)])

/-- Fully split scalar CSR row 146065, above 943231. -/
theorem row_146065 : ordinaryPi (FullData.A.row (146065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 943231) := ⟨Elkies28.K28Z026.datum944.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146065 : Fin 149155) 943231
    Elkies28.K28Z026.datum944.translatedRoot Elkies28.K28Z026.datum945.translatedRoot Elkies28.K28Z026.datum946.translatedRoot
    Elkies28.K28Z026.datum944.exponent Elkies28.K28Z026.datum945.exponent Elkies28.K28Z026.datum946.exponent
    Elkies28.K28Z026.datum944.root Elkies28.K28Z026.datum945.root Elkies28.K28Z026.datum946.root
    74361 74362 74363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum944 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum944 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum944 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum945 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum945 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum945 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum946 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum946 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum946 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146065) =
      [(74361, 2), (74362, 2), (74363, 2)])

/-- Fully split scalar CSR row 146066, above 943363. -/
theorem row_146066 : ordinaryPi (FullData.A.row (146066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 943363) := ⟨Elkies28.K28Z026.datum954.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146066 : Fin 149155) 943363
    Elkies28.K28Z026.datum954.translatedRoot Elkies28.K28Z026.datum955.translatedRoot Elkies28.K28Z026.datum956.translatedRoot
    Elkies28.K28Z026.datum954.exponent Elkies28.K28Z026.datum955.exponent Elkies28.K28Z026.datum956.exponent
    Elkies28.K28Z026.datum954.root Elkies28.K28Z026.datum955.root Elkies28.K28Z026.datum956.root
    74371 74372 74373
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum954 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum954 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum954 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum955 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum955 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum955 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum956 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum956 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum956 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74373, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146066) =
      [(74371, 2), (74372, 2), (74373, 2)])

/-- Fully split scalar CSR row 146067, above 943367. -/
theorem row_146067 : ordinaryPi (FullData.A.row (146067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 943367) := ⟨Elkies28.K28Z026.datum957.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146067 : Fin 149155) 943367
    Elkies28.K28Z026.datum957.translatedRoot Elkies28.K28Z026.datum958.translatedRoot Elkies28.K28Z026.datum959.translatedRoot
    Elkies28.K28Z026.datum957.exponent Elkies28.K28Z026.datum958.exponent Elkies28.K28Z026.datum959.exponent
    Elkies28.K28Z026.datum957.root Elkies28.K28Z026.datum958.root Elkies28.K28Z026.datum959.root
    74374 74375 74376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum957 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum957 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum957 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum958 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum958 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum958 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum959 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum959 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum959 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146067) =
      [(74374, 2), (74375, 2), (74376, 2)])

/-- Fully split scalar CSR row 146068, above 943543. -/
theorem row_146068 : ordinaryPi (FullData.A.row (146068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 943543) := ⟨Elkies28.K28Z026.datum966.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146068 : Fin 149155) 943543
    Elkies28.K28Z026.datum966.translatedRoot Elkies28.K28Z026.datum967.translatedRoot Elkies28.K28Z026.datum968.translatedRoot
    Elkies28.K28Z026.datum966.exponent Elkies28.K28Z026.datum967.exponent Elkies28.K28Z026.datum968.exponent
    Elkies28.K28Z026.datum966.root Elkies28.K28Z026.datum967.root Elkies28.K28Z026.datum968.root
    74383 74384 74385
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum966 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum966 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum966 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum967 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum967 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum967 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum968 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum968 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum968 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74385, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146068) =
      [(74383, 2), (74384, 2), (74385, 2)])

/-- Fully split scalar CSR row 146069, above 943601. -/
theorem row_146069 : ordinaryPi (FullData.A.row (146069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 943601) := ⟨Elkies28.K28Z026.datum971.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146069 : Fin 149155) 943601
    Elkies28.K28Z026.datum971.translatedRoot Elkies28.K28Z026.datum972.translatedRoot Elkies28.K28Z026.datum973.translatedRoot
    Elkies28.K28Z026.datum971.exponent Elkies28.K28Z026.datum972.exponent Elkies28.K28Z026.datum973.exponent
    Elkies28.K28Z026.datum971.root Elkies28.K28Z026.datum972.root Elkies28.K28Z026.datum973.root
    74388 74389 74390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum971 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum971 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum971 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum972 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum972 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum972 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum973 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum973 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum973 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146069) =
      [(74388, 2), (74389, 2), (74390, 2)])

/-- Fully split scalar CSR row 146070, above 943769. -/
theorem row_146070 : ordinaryPi (FullData.A.row (146070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 943769) := ⟨Elkies28.K28Z026.datum979.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146070 : Fin 149155) 943769
    Elkies28.K28Z026.datum979.translatedRoot Elkies28.K28Z026.datum980.translatedRoot Elkies28.K28Z026.datum981.translatedRoot
    Elkies28.K28Z026.datum979.exponent Elkies28.K28Z026.datum980.exponent Elkies28.K28Z026.datum981.exponent
    Elkies28.K28Z026.datum979.root Elkies28.K28Z026.datum980.root Elkies28.K28Z026.datum981.root
    74396 74397 74398
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum979 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum979 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum979 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum980 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum980 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum980 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum981 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum981 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum981 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74398, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146070) =
      [(74396, 2), (74397, 2), (74398, 2)])

/-- Fully split scalar CSR row 146071, above 943777. -/
theorem row_146071 : ordinaryPi (FullData.A.row (146071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 943777) := ⟨Elkies28.K28Z026.datum982.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146071 : Fin 149155) 943777
    Elkies28.K28Z026.datum982.translatedRoot Elkies28.K28Z026.datum983.translatedRoot Elkies28.K28Z026.datum984.translatedRoot
    Elkies28.K28Z026.datum982.exponent Elkies28.K28Z026.datum983.exponent Elkies28.K28Z026.datum984.exponent
    Elkies28.K28Z026.datum982.root Elkies28.K28Z026.datum983.root Elkies28.K28Z026.datum984.root
    74399 74400 74401
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum982 ∈ Elkies28.K28C371.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum982 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum982 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum983 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum983 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum983 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum984 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum984 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum984 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74401, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146071) =
      [(74399, 2), (74400, 2), (74401, 2)])

/-- Fully split scalar CSR row 146072, above 943819. -/
theorem row_146072 : ordinaryPi (FullData.A.row (146072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 943819) := ⟨Elkies28.K28Z026.datum987.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146072 : Fin 149155) 943819
    Elkies28.K28Z026.datum987.translatedRoot Elkies28.K28Z026.datum988.translatedRoot Elkies28.K28Z026.datum989.translatedRoot
    Elkies28.K28Z026.datum987.exponent Elkies28.K28Z026.datum988.exponent Elkies28.K28Z026.datum989.exponent
    Elkies28.K28Z026.datum987.root Elkies28.K28Z026.datum988.root Elkies28.K28Z026.datum989.root
    74404 74405 74406
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum987 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum987 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum987 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum988 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum988 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum988 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum989 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum989 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum989 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74406, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146072) =
      [(74404, 2), (74405, 2), (74406, 2)])

/-- Fully split scalar CSR row 146073, above 943843. -/
theorem row_146073 : ordinaryPi (FullData.A.row (146073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 943843) := ⟨Elkies28.K28Z026.datum992.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146073 : Fin 149155) 943843
    Elkies28.K28Z026.datum992.translatedRoot Elkies28.K28Z026.datum993.translatedRoot Elkies28.K28Z026.datum994.translatedRoot
    Elkies28.K28Z026.datum992.exponent Elkies28.K28Z026.datum993.exponent Elkies28.K28Z026.datum994.exponent
    Elkies28.K28Z026.datum992.root Elkies28.K28Z026.datum993.root Elkies28.K28Z026.datum994.root
    74409 74410 74411
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum992 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum992 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum992 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum993 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum993 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum993 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum994 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum994 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum994 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74411, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146073) =
      [(74409, 2), (74410, 2), (74411, 2)])

/-- Fully split scalar CSR row 146074, above 944179. -/
theorem row_146074 : ordinaryPi (FullData.A.row (146074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 944179) := ⟨Elkies28.K28Z027.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146074 : Fin 149155) 944179
    Elkies28.K28Z027.datum007.translatedRoot Elkies28.K28Z027.datum008.translatedRoot Elkies28.K28Z027.datum009.translatedRoot
    Elkies28.K28Z027.datum007.exponent Elkies28.K28Z027.datum008.exponent Elkies28.K28Z027.datum009.exponent
    Elkies28.K28Z027.datum007.root Elkies28.K28Z027.datum008.root Elkies28.K28Z027.datum009.root
    74424 74425 74426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum007 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum007 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum007 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum008 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum008 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum008 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum009 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum009 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum009 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146074) =
      [(74424, 2), (74425, 2), (74426, 2)])

/-- Fully split scalar CSR row 146075, above 944257. -/
theorem row_146075 : ordinaryPi (FullData.A.row (146075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 944257) := ⟨Elkies28.K28Z027.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146075 : Fin 149155) 944257
    Elkies28.K28Z027.datum012.translatedRoot Elkies28.K28Z027.datum013.translatedRoot Elkies28.K28Z027.datum014.translatedRoot
    Elkies28.K28Z027.datum012.exponent Elkies28.K28Z027.datum013.exponent Elkies28.K28Z027.datum014.exponent
    Elkies28.K28Z027.datum012.root Elkies28.K28Z027.datum013.root Elkies28.K28Z027.datum014.root
    74429 74430 74431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum012 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum012 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum012 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum013 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum013 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum013 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum014 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum014 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum014 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146075) =
      [(74429, 2), (74430, 2), (74431, 2)])

/-- Fully split scalar CSR row 146076, above 944369. -/
theorem row_146076 : ordinaryPi (FullData.A.row (146076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 944369) := ⟨Elkies28.K28Z027.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146076 : Fin 149155) 944369
    Elkies28.K28Z027.datum019.translatedRoot Elkies28.K28Z027.datum020.translatedRoot Elkies28.K28Z027.datum021.translatedRoot
    Elkies28.K28Z027.datum019.exponent Elkies28.K28Z027.datum020.exponent Elkies28.K28Z027.datum021.exponent
    Elkies28.K28Z027.datum019.root Elkies28.K28Z027.datum020.root Elkies28.K28Z027.datum021.root
    74436 74437 74438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum019 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum019 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum019 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum020 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum020 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum020 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum021 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum021 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum021 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146076) =
      [(74436, 2), (74437, 2), (74438, 2)])

/-- Fully split scalar CSR row 146077, above 944453. -/
theorem row_146077 : ordinaryPi (FullData.A.row (146077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 944453) := ⟨Elkies28.K28Z027.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146077 : Fin 149155) 944453
    Elkies28.K28Z027.datum025.translatedRoot Elkies28.K28Z027.datum026.translatedRoot Elkies28.K28Z027.datum027.translatedRoot
    Elkies28.K28Z027.datum025.exponent Elkies28.K28Z027.datum026.exponent Elkies28.K28Z027.datum027.exponent
    Elkies28.K28Z027.datum025.root Elkies28.K28Z027.datum026.root Elkies28.K28Z027.datum027.root
    74442 74443 74444
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum025 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum025 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum025 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum026 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum026 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum026 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum027 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum027 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum027 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74444, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146077) =
      [(74442, 2), (74443, 2), (74444, 2)])

/-- Fully split scalar CSR row 146078, above 944467. -/
theorem row_146078 : ordinaryPi (FullData.A.row (146078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 944467) := ⟨Elkies28.K28Z027.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146078 : Fin 149155) 944467
    Elkies28.K28Z027.datum028.translatedRoot Elkies28.K28Z027.datum029.translatedRoot Elkies28.K28Z027.datum030.translatedRoot
    Elkies28.K28Z027.datum028.exponent Elkies28.K28Z027.datum029.exponent Elkies28.K28Z027.datum030.exponent
    Elkies28.K28Z027.datum028.root Elkies28.K28Z027.datum029.root Elkies28.K28Z027.datum030.root
    74445 74446 74447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum028 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum028 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum028 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum029 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum029 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum029 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum030 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum030 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum030 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146078) =
      [(74445, 2), (74446, 2), (74447, 2)])

/-- Fully split scalar CSR row 146079, above 944519. -/
theorem row_146079 : ordinaryPi (FullData.A.row (146079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 944519) := ⟨Elkies28.K28Z027.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146079 : Fin 149155) 944519
    Elkies28.K28Z027.datum033.translatedRoot Elkies28.K28Z027.datum034.translatedRoot Elkies28.K28Z027.datum035.translatedRoot
    Elkies28.K28Z027.datum033.exponent Elkies28.K28Z027.datum034.exponent Elkies28.K28Z027.datum035.exponent
    Elkies28.K28Z027.datum033.root Elkies28.K28Z027.datum034.root Elkies28.K28Z027.datum035.root
    74450 74451 74452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum033 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum033 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum033 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum034 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum034 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum034 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum035 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum035 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum035 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146079) =
      [(74450, 2), (74451, 2), (74452, 2)])

/-- Fully split scalar CSR row 146080, above 944687. -/
theorem row_146080 : ordinaryPi (FullData.A.row (146080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 944687) := ⟨Elkies28.K28Z027.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146080 : Fin 149155) 944687
    Elkies28.K28Z027.datum043.translatedRoot Elkies28.K28Z027.datum044.translatedRoot Elkies28.K28Z027.datum045.translatedRoot
    Elkies28.K28Z027.datum043.exponent Elkies28.K28Z027.datum044.exponent Elkies28.K28Z027.datum045.exponent
    Elkies28.K28Z027.datum043.root Elkies28.K28Z027.datum044.root Elkies28.K28Z027.datum045.root
    74460 74461 74462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum043 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum043 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum043 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum044 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum044 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum044 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum045 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum045 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum045 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146080) =
      [(74460, 2), (74461, 2), (74462, 2)])

/-- Fully split scalar CSR row 146081, above 944711. -/
theorem row_146081 : ordinaryPi (FullData.A.row (146081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 944711) := ⟨Elkies28.K28Z027.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146081 : Fin 149155) 944711
    Elkies28.K28Z027.datum047.translatedRoot Elkies28.K28Z027.datum048.translatedRoot Elkies28.K28Z027.datum049.translatedRoot
    Elkies28.K28Z027.datum047.exponent Elkies28.K28Z027.datum048.exponent Elkies28.K28Z027.datum049.exponent
    Elkies28.K28Z027.datum047.root Elkies28.K28Z027.datum048.root Elkies28.K28Z027.datum049.root
    74464 74465 74466
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum047 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum047 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum047 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum048 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum048 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum048 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum049 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum049 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum049 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74466, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146081) =
      [(74464, 2), (74465, 2), (74466, 2)])

/-- Fully split scalar CSR row 146082, above 944717. -/
theorem row_146082 : ordinaryPi (FullData.A.row (146082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 944717) := ⟨Elkies28.K28Z027.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146082 : Fin 149155) 944717
    Elkies28.K28Z027.datum050.translatedRoot Elkies28.K28Z027.datum051.translatedRoot Elkies28.K28Z027.datum052.translatedRoot
    Elkies28.K28Z027.datum050.exponent Elkies28.K28Z027.datum051.exponent Elkies28.K28Z027.datum052.exponent
    Elkies28.K28Z027.datum050.root Elkies28.K28Z027.datum051.root Elkies28.K28Z027.datum052.root
    74467 74468 74469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum050 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum050 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum050 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum051 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum051 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum051 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum052 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum052 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum052 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146082) =
      [(74467, 2), (74468, 2), (74469, 2)])

/-- Fully split scalar CSR row 146083, above 944729. -/
theorem row_146083 : ordinaryPi (FullData.A.row (146083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 944729) := ⟨Elkies28.K28Z027.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146083 : Fin 149155) 944729
    Elkies28.K28Z027.datum053.translatedRoot Elkies28.K28Z027.datum054.translatedRoot Elkies28.K28Z027.datum055.translatedRoot
    Elkies28.K28Z027.datum053.exponent Elkies28.K28Z027.datum054.exponent Elkies28.K28Z027.datum055.exponent
    Elkies28.K28Z027.datum053.root Elkies28.K28Z027.datum054.root Elkies28.K28Z027.datum055.root
    74470 74471 74472
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum053 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum053 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum053 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum054 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum054 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum054 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum055 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum055 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum055 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74472, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146083) =
      [(74470, 2), (74471, 2), (74472, 2)])

/-- Fully split scalar CSR row 146084, above 944873. -/
theorem row_146084 : ordinaryPi (FullData.A.row (146084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 944873) := ⟨Elkies28.K28Z027.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146084 : Fin 149155) 944873
    Elkies28.K28Z027.datum061.translatedRoot Elkies28.K28Z027.datum062.translatedRoot Elkies28.K28Z027.datum063.translatedRoot
    Elkies28.K28Z027.datum061.exponent Elkies28.K28Z027.datum062.exponent Elkies28.K28Z027.datum063.exponent
    Elkies28.K28Z027.datum061.root Elkies28.K28Z027.datum062.root Elkies28.K28Z027.datum063.root
    74478 74479 74480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum061 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum061 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum061 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum062 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum062 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum062 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum063 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum063 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum063 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146084) =
      [(74478, 2), (74479, 2), (74480, 2)])

/-- Fully split scalar CSR row 146085, above 944897. -/
theorem row_146085 : ordinaryPi (FullData.A.row (146085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 944897) := ⟨Elkies28.K28Z027.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146085 : Fin 149155) 944897
    Elkies28.K28Z027.datum065.translatedRoot Elkies28.K28Z027.datum066.translatedRoot Elkies28.K28Z027.datum067.translatedRoot
    Elkies28.K28Z027.datum065.exponent Elkies28.K28Z027.datum066.exponent Elkies28.K28Z027.datum067.exponent
    Elkies28.K28Z027.datum065.root Elkies28.K28Z027.datum066.root Elkies28.K28Z027.datum067.root
    74482 74483 74484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum065 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum065 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum065 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum066 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum066 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum066 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum067 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum067 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum067 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146085) =
      [(74482, 2), (74483, 2), (74484, 2)])

/-- Fully split scalar CSR row 146086, above 944899. -/
theorem row_146086 : ordinaryPi (FullData.A.row (146086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 944899) := ⟨Elkies28.K28Z027.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146086 : Fin 149155) 944899
    Elkies28.K28Z027.datum068.translatedRoot Elkies28.K28Z027.datum069.translatedRoot Elkies28.K28Z027.datum070.translatedRoot
    Elkies28.K28Z027.datum068.exponent Elkies28.K28Z027.datum069.exponent Elkies28.K28Z027.datum070.exponent
    Elkies28.K28Z027.datum068.root Elkies28.K28Z027.datum069.root Elkies28.K28Z027.datum070.root
    74485 74486 74487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum068 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum068 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum068 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum069 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum069 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum069 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum070 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum070 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum070 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146086) =
      [(74485, 2), (74486, 2), (74487, 2)])

/-- Fully split scalar CSR row 146087, above 945151. -/
theorem row_146087 : ordinaryPi (FullData.A.row (146087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 945151) := ⟨Elkies28.K28Z027.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146087 : Fin 149155) 945151
    Elkies28.K28Z027.datum077.translatedRoot Elkies28.K28Z027.datum078.translatedRoot Elkies28.K28Z027.datum079.translatedRoot
    Elkies28.K28Z027.datum077.exponent Elkies28.K28Z027.datum078.exponent Elkies28.K28Z027.datum079.exponent
    Elkies28.K28Z027.datum077.root Elkies28.K28Z027.datum078.root Elkies28.K28Z027.datum079.root
    74494 74495 74496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum077 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum077 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum077 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum078 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum078 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum078 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum079 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum079 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum079 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146087) =
      [(74494, 2), (74495, 2), (74496, 2)])

/-- Fully split scalar CSR row 146088, above 945211. -/
theorem row_146088 : ordinaryPi (FullData.A.row (146088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 945211) := ⟨Elkies28.K28Z027.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146088 : Fin 149155) 945211
    Elkies28.K28Z027.datum080.translatedRoot Elkies28.K28Z027.datum081.translatedRoot Elkies28.K28Z027.datum082.translatedRoot
    Elkies28.K28Z027.datum080.exponent Elkies28.K28Z027.datum081.exponent Elkies28.K28Z027.datum082.exponent
    Elkies28.K28Z027.datum080.root Elkies28.K28Z027.datum081.root Elkies28.K28Z027.datum082.root
    74497 74498 74499
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum080 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum080 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum080 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum081 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum081 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum081 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum082 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum082 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum082 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74499, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146088) =
      [(74497, 2), (74498, 2), (74499, 2)])

/-- Fully split scalar CSR row 146089, above 945473. -/
theorem row_146089 : ordinaryPi (FullData.A.row (146089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 945473) := ⟨Elkies28.K28Z027.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146089 : Fin 149155) 945473
    Elkies28.K28Z027.datum094.translatedRoot Elkies28.K28Z027.datum095.translatedRoot Elkies28.K28Z027.datum096.translatedRoot
    Elkies28.K28Z027.datum094.exponent Elkies28.K28Z027.datum095.exponent Elkies28.K28Z027.datum096.exponent
    Elkies28.K28Z027.datum094.root Elkies28.K28Z027.datum095.root Elkies28.K28Z027.datum096.root
    74511 74512 74513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum094 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum094 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum094 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum095 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum095 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum095 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum096 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum096 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum096 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146089) =
      [(74511, 2), (74512, 2), (74513, 2)])

/-- Fully split scalar CSR row 146090, above 945673. -/
theorem row_146090 : ordinaryPi (FullData.A.row (146090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 945673) := ⟨Elkies28.K28Z027.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146090 : Fin 149155) 945673
    Elkies28.K28Z027.datum105.translatedRoot Elkies28.K28Z027.datum106.translatedRoot Elkies28.K28Z027.datum107.translatedRoot
    Elkies28.K28Z027.datum105.exponent Elkies28.K28Z027.datum106.exponent Elkies28.K28Z027.datum107.exponent
    Elkies28.K28Z027.datum105.root Elkies28.K28Z027.datum106.root Elkies28.K28Z027.datum107.root
    74522 74523 74524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum105 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum105 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum105 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum106 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum106 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum106 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum107 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum107 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum107 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146090) =
      [(74522, 2), (74523, 2), (74524, 2)])

/-- Fully split scalar CSR row 146091, above 945677. -/
theorem row_146091 : ordinaryPi (FullData.A.row (146091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 945677) := ⟨Elkies28.K28Z027.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146091 : Fin 149155) 945677
    Elkies28.K28Z027.datum108.translatedRoot Elkies28.K28Z027.datum109.translatedRoot Elkies28.K28Z027.datum110.translatedRoot
    Elkies28.K28Z027.datum108.exponent Elkies28.K28Z027.datum109.exponent Elkies28.K28Z027.datum110.exponent
    Elkies28.K28Z027.datum108.root Elkies28.K28Z027.datum109.root Elkies28.K28Z027.datum110.root
    74525 74526 74527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum108 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum108 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum108 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum109 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum109 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum109 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum110 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum110 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum110 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146091) =
      [(74525, 2), (74526, 2), (74527, 2)])

/-- Fully split scalar CSR row 146092, above 945817. -/
theorem row_146092 : ordinaryPi (FullData.A.row (146092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 945817) := ⟨Elkies28.K28Z027.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146092 : Fin 149155) 945817
    Elkies28.K28Z027.datum118.translatedRoot Elkies28.K28Z027.datum119.translatedRoot Elkies28.K28Z027.datum120.translatedRoot
    Elkies28.K28Z027.datum118.exponent Elkies28.K28Z027.datum119.exponent Elkies28.K28Z027.datum120.exponent
    Elkies28.K28Z027.datum118.root Elkies28.K28Z027.datum119.root Elkies28.K28Z027.datum120.root
    74535 74536 74537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum118 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum118 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum118 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum119 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum119 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum119 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum120 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum120 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum120 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146092) =
      [(74535, 2), (74536, 2), (74537, 2)])

/-- Fully split scalar CSR row 146093, above 945881. -/
theorem row_146093 : ordinaryPi (FullData.A.row (146093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 945881) := ⟨Elkies28.K28Z027.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146093 : Fin 149155) 945881
    Elkies28.K28Z027.datum123.translatedRoot Elkies28.K28Z027.datum124.translatedRoot Elkies28.K28Z027.datum125.translatedRoot
    Elkies28.K28Z027.datum123.exponent Elkies28.K28Z027.datum124.exponent Elkies28.K28Z027.datum125.exponent
    Elkies28.K28Z027.datum123.root Elkies28.K28Z027.datum124.root Elkies28.K28Z027.datum125.root
    74540 74541 74542
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum123 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum123 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum123 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum124 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum124 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum124 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum125 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum125 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum125 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74542, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146093) =
      [(74540, 2), (74541, 2), (74542, 2)])

/-- Fully split scalar CSR row 146094, above 946091. -/
theorem row_146094 : ordinaryPi (FullData.A.row (146094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 946091) := ⟨Elkies28.K28Z027.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146094 : Fin 149155) 946091
    Elkies28.K28Z027.datum139.translatedRoot Elkies28.K28Z027.datum140.translatedRoot Elkies28.K28Z027.datum141.translatedRoot
    Elkies28.K28Z027.datum139.exponent Elkies28.K28Z027.datum140.exponent Elkies28.K28Z027.datum141.exponent
    Elkies28.K28Z027.datum139.root Elkies28.K28Z027.datum140.root Elkies28.K28Z027.datum141.root
    74556 74557 74558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum139 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum139 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum139 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum140 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum140 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum140 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum141 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum141 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum141 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146094) =
      [(74556, 2), (74557, 2), (74558, 2)])

/-- Fully split scalar CSR row 146095, above 946111. -/
theorem row_146095 : ordinaryPi (FullData.A.row (146095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 946111) := ⟨Elkies28.K28Z027.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146095 : Fin 149155) 946111
    Elkies28.K28Z027.datum143.translatedRoot Elkies28.K28Z027.datum144.translatedRoot Elkies28.K28Z027.datum145.translatedRoot
    Elkies28.K28Z027.datum143.exponent Elkies28.K28Z027.datum144.exponent Elkies28.K28Z027.datum145.exponent
    Elkies28.K28Z027.datum143.root Elkies28.K28Z027.datum144.root Elkies28.K28Z027.datum145.root
    74560 74561 74562
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum143 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum143 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum143 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum144 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum144 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum144 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum145 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum145 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum145 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74562, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146095) =
      [(74560, 2), (74561, 2), (74562, 2)])

/-- Fully split scalar CSR row 146096, above 946133. -/
theorem row_146096 : ordinaryPi (FullData.A.row (146096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 946133) := ⟨Elkies28.K28Z027.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146096 : Fin 149155) 946133
    Elkies28.K28Z027.datum147.translatedRoot Elkies28.K28Z027.datum148.translatedRoot Elkies28.K28Z027.datum149.translatedRoot
    Elkies28.K28Z027.datum147.exponent Elkies28.K28Z027.datum148.exponent Elkies28.K28Z027.datum149.exponent
    Elkies28.K28Z027.datum147.root Elkies28.K28Z027.datum148.root Elkies28.K28Z027.datum149.root
    74564 74565 74566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum147 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum147 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum147 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum148 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum148 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum148 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum149 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum149 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum149 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146096) =
      [(74564, 2), (74565, 2), (74566, 2)])

/-- Fully split scalar CSR row 146097, above 946273. -/
theorem row_146097 : ordinaryPi (FullData.A.row (146097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 946273) := ⟨Elkies28.K28Z027.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146097 : Fin 149155) 946273
    Elkies28.K28Z027.datum152.translatedRoot Elkies28.K28Z027.datum153.translatedRoot Elkies28.K28Z027.datum154.translatedRoot
    Elkies28.K28Z027.datum152.exponent Elkies28.K28Z027.datum153.exponent Elkies28.K28Z027.datum154.exponent
    Elkies28.K28Z027.datum152.root Elkies28.K28Z027.datum153.root Elkies28.K28Z027.datum154.root
    74569 74570 74571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum152 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum152 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum152 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum153 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum153 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum153 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum154 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum154 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum154 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146097) =
      [(74569, 2), (74570, 2), (74571, 2)])

/-- Fully split scalar CSR row 146098, above 946417. -/
theorem row_146098 : ordinaryPi (FullData.A.row (146098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 946417) := ⟨Elkies28.K28Z027.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146098 : Fin 149155) 946417
    Elkies28.K28Z027.datum161.translatedRoot Elkies28.K28Z027.datum162.translatedRoot Elkies28.K28Z027.datum163.translatedRoot
    Elkies28.K28Z027.datum161.exponent Elkies28.K28Z027.datum162.exponent Elkies28.K28Z027.datum163.exponent
    Elkies28.K28Z027.datum161.root Elkies28.K28Z027.datum162.root Elkies28.K28Z027.datum163.root
    74578 74579 74580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum161 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum161 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum161 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum162 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum162 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum162 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum163 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum163 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum163 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146098) =
      [(74578, 2), (74579, 2), (74580, 2)])

/-- Fully split scalar CSR row 146099, above 946453. -/
theorem row_146099 : ordinaryPi (FullData.A.row (146099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 946453) := ⟨Elkies28.K28Z027.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146099 : Fin 149155) 946453
    Elkies28.K28Z027.datum164.translatedRoot Elkies28.K28Z027.datum165.translatedRoot Elkies28.K28Z027.datum166.translatedRoot
    Elkies28.K28Z027.datum164.exponent Elkies28.K28Z027.datum165.exponent Elkies28.K28Z027.datum166.exponent
    Elkies28.K28Z027.datum164.root Elkies28.K28Z027.datum165.root Elkies28.K28Z027.datum166.root
    74581 74582 74583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum164 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum164 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum164 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum165 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum165 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum165 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum166 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum166 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum166 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146099) =
      [(74581, 2), (74582, 2), (74583, 2)])

/-- Fully split scalar CSR row 146100, above 946697. -/
theorem row_146100 : ordinaryPi (FullData.A.row (146100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 946697) := ⟨Elkies28.K28Z027.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146100 : Fin 149155) 946697
    Elkies28.K28Z027.datum173.translatedRoot Elkies28.K28Z027.datum174.translatedRoot Elkies28.K28Z027.datum175.translatedRoot
    Elkies28.K28Z027.datum173.exponent Elkies28.K28Z027.datum174.exponent Elkies28.K28Z027.datum175.exponent
    Elkies28.K28Z027.datum173.root Elkies28.K28Z027.datum174.root Elkies28.K28Z027.datum175.root
    74590 74591 74592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum173 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum173 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum173 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum174 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum174 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum174 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum175 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum175 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum175 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146100) =
      [(74590, 2), (74591, 2), (74592, 2)])

/-- Fully split scalar CSR row 146101, above 946753. -/
theorem row_146101 : ordinaryPi (FullData.A.row (146101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 946753) := ⟨Elkies28.K28Z027.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146101 : Fin 149155) 946753
    Elkies28.K28Z027.datum178.translatedRoot Elkies28.K28Z027.datum179.translatedRoot Elkies28.K28Z027.datum180.translatedRoot
    Elkies28.K28Z027.datum178.exponent Elkies28.K28Z027.datum179.exponent Elkies28.K28Z027.datum180.exponent
    Elkies28.K28Z027.datum178.root Elkies28.K28Z027.datum179.root Elkies28.K28Z027.datum180.root
    74595 74596 74597
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum178 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum178 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum178 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum179 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum179 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum179 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum180 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum180 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum180 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74597, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146101) =
      [(74595, 2), (74596, 2), (74597, 2)])

/-- Fully split scalar CSR row 146102, above 946783. -/
theorem row_146102 : ordinaryPi (FullData.A.row (146102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 946783) := ⟨Elkies28.K28Z027.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146102 : Fin 149155) 946783
    Elkies28.K28Z027.datum182.translatedRoot Elkies28.K28Z027.datum183.translatedRoot Elkies28.K28Z027.datum184.translatedRoot
    Elkies28.K28Z027.datum182.exponent Elkies28.K28Z027.datum183.exponent Elkies28.K28Z027.datum184.exponent
    Elkies28.K28Z027.datum182.root Elkies28.K28Z027.datum183.root Elkies28.K28Z027.datum184.root
    74599 74600 74601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum182 ∈ Elkies28.K28C372.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum182 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum182 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum183 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum183 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum183 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum184 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum184 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum184 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146102) =
      [(74599, 2), (74600, 2), (74601, 2)])

/-- Fully split scalar CSR row 146103, above 946819. -/
theorem row_146103 : ordinaryPi (FullData.A.row (146103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 946819) := ⟨Elkies28.K28Z027.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146103 : Fin 149155) 946819
    Elkies28.K28Z027.datum186.translatedRoot Elkies28.K28Z027.datum187.translatedRoot Elkies28.K28Z027.datum188.translatedRoot
    Elkies28.K28Z027.datum186.exponent Elkies28.K28Z027.datum187.exponent Elkies28.K28Z027.datum188.exponent
    Elkies28.K28Z027.datum186.root Elkies28.K28Z027.datum187.root Elkies28.K28Z027.datum188.root
    74603 74604 74605
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum186 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum186 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum186 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum187 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum187 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum187 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum188 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum188 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum188 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74605, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146103) =
      [(74603, 2), (74604, 2), (74605, 2)])

/-- Fully split scalar CSR row 146104, above 946877. -/
theorem row_146104 : ordinaryPi (FullData.A.row (146104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 946877) := ⟨Elkies28.K28Z027.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146104 : Fin 149155) 946877
    Elkies28.K28Z027.datum192.translatedRoot Elkies28.K28Z027.datum193.translatedRoot Elkies28.K28Z027.datum194.translatedRoot
    Elkies28.K28Z027.datum192.exponent Elkies28.K28Z027.datum193.exponent Elkies28.K28Z027.datum194.exponent
    Elkies28.K28Z027.datum192.root Elkies28.K28Z027.datum193.root Elkies28.K28Z027.datum194.root
    74609 74610 74611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum192 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum192 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum192 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum193 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum193 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum193 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum194 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum194 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum194 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146104) =
      [(74609, 2), (74610, 2), (74611, 2)])

/-- Fully split scalar CSR row 146105, above 947183. -/
theorem row_146105 : ordinaryPi (FullData.A.row (146105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 947183) := ⟨Elkies28.K28Z027.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146105 : Fin 149155) 947183
    Elkies28.K28Z027.datum206.translatedRoot Elkies28.K28Z027.datum207.translatedRoot Elkies28.K28Z027.datum208.translatedRoot
    Elkies28.K28Z027.datum206.exponent Elkies28.K28Z027.datum207.exponent Elkies28.K28Z027.datum208.exponent
    Elkies28.K28Z027.datum206.root Elkies28.K28Z027.datum207.root Elkies28.K28Z027.datum208.root
    74623 74624 74625
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum206 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum206 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum206 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum207 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum207 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum207 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum208 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum208 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum208 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74625, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146105) =
      [(74623, 2), (74624, 2), (74625, 2)])

/-- Fully split scalar CSR row 146106, above 947203. -/
theorem row_146106 : ordinaryPi (FullData.A.row (146106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 947203) := ⟨Elkies28.K28Z027.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146106 : Fin 149155) 947203
    Elkies28.K28Z027.datum210.translatedRoot Elkies28.K28Z027.datum211.translatedRoot Elkies28.K28Z027.datum212.translatedRoot
    Elkies28.K28Z027.datum210.exponent Elkies28.K28Z027.datum211.exponent Elkies28.K28Z027.datum212.exponent
    Elkies28.K28Z027.datum210.root Elkies28.K28Z027.datum211.root Elkies28.K28Z027.datum212.root
    74627 74628 74629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum210 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum210 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum210 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum211 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum211 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum211 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum212 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum212 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum212 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146106) =
      [(74627, 2), (74628, 2), (74629, 2)])

/-- Fully split scalar CSR row 146107, above 947483. -/
theorem row_146107 : ordinaryPi (FullData.A.row (146107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 947483) := ⟨Elkies28.K28Z027.datum225.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146107 : Fin 149155) 947483
    Elkies28.K28Z027.datum225.translatedRoot Elkies28.K28Z027.datum226.translatedRoot Elkies28.K28Z027.datum227.translatedRoot
    Elkies28.K28Z027.datum225.exponent Elkies28.K28Z027.datum226.exponent Elkies28.K28Z027.datum227.exponent
    Elkies28.K28Z027.datum225.root Elkies28.K28Z027.datum226.root Elkies28.K28Z027.datum227.root
    74642 74643 74644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum225 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum225 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum225 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum226 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum226 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum226 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum227 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum227 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum227 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146107) =
      [(74642, 2), (74643, 2), (74644, 2)])

/-- Fully split scalar CSR row 146108, above 947509. -/
theorem row_146108 : ordinaryPi (FullData.A.row (146108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 947509) := ⟨Elkies28.K28Z027.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146108 : Fin 149155) 947509
    Elkies28.K28Z027.datum229.translatedRoot Elkies28.K28Z027.datum230.translatedRoot Elkies28.K28Z027.datum231.translatedRoot
    Elkies28.K28Z027.datum229.exponent Elkies28.K28Z027.datum230.exponent Elkies28.K28Z027.datum231.exponent
    Elkies28.K28Z027.datum229.root Elkies28.K28Z027.datum230.root Elkies28.K28Z027.datum231.root
    74646 74647 74648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum229 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum229 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum229 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum230 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum230 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum230 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum231 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum231 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum231 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146108) =
      [(74646, 2), (74647, 2), (74648, 2)])

/-- Fully split scalar CSR row 146109, above 947603. -/
theorem row_146109 : ordinaryPi (FullData.A.row (146109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 947603) := ⟨Elkies28.K28Z027.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146109 : Fin 149155) 947603
    Elkies28.K28Z027.datum234.translatedRoot Elkies28.K28Z027.datum235.translatedRoot Elkies28.K28Z027.datum236.translatedRoot
    Elkies28.K28Z027.datum234.exponent Elkies28.K28Z027.datum235.exponent Elkies28.K28Z027.datum236.exponent
    Elkies28.K28Z027.datum234.root Elkies28.K28Z027.datum235.root Elkies28.K28Z027.datum236.root
    74651 74652 74653
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum234 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum234 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum234 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum235 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum235 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum235 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum236 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum236 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum236 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74653, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146109) =
      [(74651, 2), (74652, 2), (74653, 2)])

/-- Fully split scalar CSR row 146110, above 947707. -/
theorem row_146110 : ordinaryPi (FullData.A.row (146110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 947707) := ⟨Elkies28.K28Z027.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146110 : Fin 149155) 947707
    Elkies28.K28Z027.datum241.translatedRoot Elkies28.K28Z027.datum242.translatedRoot Elkies28.K28Z027.datum243.translatedRoot
    Elkies28.K28Z027.datum241.exponent Elkies28.K28Z027.datum242.exponent Elkies28.K28Z027.datum243.exponent
    Elkies28.K28Z027.datum241.root Elkies28.K28Z027.datum242.root Elkies28.K28Z027.datum243.root
    74658 74659 74660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum241 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum241 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum241 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum242 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum242 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum242 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum243 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum243 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum243 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146110) =
      [(74658, 2), (74659, 2), (74660, 2)])

/-- Fully split scalar CSR row 146111, above 947729. -/
theorem row_146111 : ordinaryPi (FullData.A.row (146111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 947729) := ⟨Elkies28.K28Z027.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146111 : Fin 149155) 947729
    Elkies28.K28Z027.datum246.translatedRoot Elkies28.K28Z027.datum247.translatedRoot Elkies28.K28Z027.datum248.translatedRoot
    Elkies28.K28Z027.datum246.exponent Elkies28.K28Z027.datum247.exponent Elkies28.K28Z027.datum248.exponent
    Elkies28.K28Z027.datum246.root Elkies28.K28Z027.datum247.root Elkies28.K28Z027.datum248.root
    74663 74664 74665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum246 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum246 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum246 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum247 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum247 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum247 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum248 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum248 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum248 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146111) =
      [(74663, 2), (74664, 2), (74665, 2)])

/-- Fully split scalar CSR row 146112, above 947741. -/
theorem row_146112 : ordinaryPi (FullData.A.row (146112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 947741) := ⟨Elkies28.K28Z027.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146112 : Fin 149155) 947741
    Elkies28.K28Z027.datum249.translatedRoot Elkies28.K28Z027.datum250.translatedRoot Elkies28.K28Z027.datum251.translatedRoot
    Elkies28.K28Z027.datum249.exponent Elkies28.K28Z027.datum250.exponent Elkies28.K28Z027.datum251.exponent
    Elkies28.K28Z027.datum249.root Elkies28.K28Z027.datum250.root Elkies28.K28Z027.datum251.root
    74666 74667 74668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum249 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum249 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum249 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum250 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum250 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum250 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum251 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum251 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum251 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146112) =
      [(74666, 2), (74667, 2), (74668, 2)])

/-- Fully split scalar CSR row 146113, above 947987. -/
theorem row_146113 : ordinaryPi (FullData.A.row (146113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 947987) := ⟨Elkies28.K28Z027.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146113 : Fin 149155) 947987
    Elkies28.K28Z027.datum261.translatedRoot Elkies28.K28Z027.datum262.translatedRoot Elkies28.K28Z027.datum263.translatedRoot
    Elkies28.K28Z027.datum261.exponent Elkies28.K28Z027.datum262.exponent Elkies28.K28Z027.datum263.exponent
    Elkies28.K28Z027.datum261.root Elkies28.K28Z027.datum262.root Elkies28.K28Z027.datum263.root
    74678 74679 74680
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum261 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum261 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum261 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum262 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum262 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum262 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum263 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum263 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum263 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74680, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146113) =
      [(74678, 2), (74679, 2), (74680, 2)])

/-- Fully split scalar CSR row 146114, above 948049. -/
theorem row_146114 : ordinaryPi (FullData.A.row (146114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 948049) := ⟨Elkies28.K28Z027.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146114 : Fin 149155) 948049
    Elkies28.K28Z027.datum266.translatedRoot Elkies28.K28Z027.datum267.translatedRoot Elkies28.K28Z027.datum268.translatedRoot
    Elkies28.K28Z027.datum266.exponent Elkies28.K28Z027.datum267.exponent Elkies28.K28Z027.datum268.exponent
    Elkies28.K28Z027.datum266.root Elkies28.K28Z027.datum267.root Elkies28.K28Z027.datum268.root
    74683 74684 74685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum266 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum266 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum266 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum267 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum267 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum267 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum268 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum268 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum268 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146114) =
      [(74683, 2), (74684, 2), (74685, 2)])

/-- Fully split scalar CSR row 146115, above 948253. -/
theorem row_146115 : ordinaryPi (FullData.A.row (146115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 948253) := ⟨Elkies28.K28Z027.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146115 : Fin 149155) 948253
    Elkies28.K28Z027.datum275.translatedRoot Elkies28.K28Z027.datum276.translatedRoot Elkies28.K28Z027.datum277.translatedRoot
    Elkies28.K28Z027.datum275.exponent Elkies28.K28Z027.datum276.exponent Elkies28.K28Z027.datum277.exponent
    Elkies28.K28Z027.datum275.root Elkies28.K28Z027.datum276.root Elkies28.K28Z027.datum277.root
    74692 74693 74694
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum275 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum275 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum275 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum276 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum276 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum276 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum277 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum277 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum277 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74694, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146115) =
      [(74692, 2), (74693, 2), (74694, 2)])

/-- Fully split scalar CSR row 146116, above 948317. -/
theorem row_146116 : ordinaryPi (FullData.A.row (146116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 948317) := ⟨Elkies28.K28Z027.datum280.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146116 : Fin 149155) 948317
    Elkies28.K28Z027.datum280.translatedRoot Elkies28.K28Z027.datum281.translatedRoot Elkies28.K28Z027.datum282.translatedRoot
    Elkies28.K28Z027.datum280.exponent Elkies28.K28Z027.datum281.exponent Elkies28.K28Z027.datum282.exponent
    Elkies28.K28Z027.datum280.root Elkies28.K28Z027.datum281.root Elkies28.K28Z027.datum282.root
    74697 74698 74699
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum280 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum280 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum280 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum281 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum281 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum281 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum282 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum282 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum282 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74699, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146116) =
      [(74697, 2), (74698, 2), (74699, 2)])

/-- Fully split scalar CSR row 146117, above 948331. -/
theorem row_146117 : ordinaryPi (FullData.A.row (146117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 948331) := ⟨Elkies28.K28Z027.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146117 : Fin 149155) 948331
    Elkies28.K28Z027.datum283.translatedRoot Elkies28.K28Z027.datum284.translatedRoot Elkies28.K28Z027.datum285.translatedRoot
    Elkies28.K28Z027.datum283.exponent Elkies28.K28Z027.datum284.exponent Elkies28.K28Z027.datum285.exponent
    Elkies28.K28Z027.datum283.root Elkies28.K28Z027.datum284.root Elkies28.K28Z027.datum285.root
    74700 74701 74702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum283 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum283 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum283 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum284 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum284 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum284 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum285 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum285 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum285 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146117) =
      [(74700, 2), (74701, 2), (74702, 2)])

/-- Fully split scalar CSR row 146118, above 948377. -/
theorem row_146118 : ordinaryPi (FullData.A.row (146118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 948377) := ⟨Elkies28.K28Z027.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146118 : Fin 149155) 948377
    Elkies28.K28Z027.datum287.translatedRoot Elkies28.K28Z027.datum288.translatedRoot Elkies28.K28Z027.datum289.translatedRoot
    Elkies28.K28Z027.datum287.exponent Elkies28.K28Z027.datum288.exponent Elkies28.K28Z027.datum289.exponent
    Elkies28.K28Z027.datum287.root Elkies28.K28Z027.datum288.root Elkies28.K28Z027.datum289.root
    74704 74705 74706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum287 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum287 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum287 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum288 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum288 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum288 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum289 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum289 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum289 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146118) =
      [(74704, 2), (74705, 2), (74706, 2)])

/-- Fully split scalar CSR row 146119, above 948547. -/
theorem row_146119 : ordinaryPi (FullData.A.row (146119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 948547) := ⟨Elkies28.K28Z027.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146119 : Fin 149155) 948547
    Elkies28.K28Z027.datum294.translatedRoot Elkies28.K28Z027.datum295.translatedRoot Elkies28.K28Z027.datum296.translatedRoot
    Elkies28.K28Z027.datum294.exponent Elkies28.K28Z027.datum295.exponent Elkies28.K28Z027.datum296.exponent
    Elkies28.K28Z027.datum294.root Elkies28.K28Z027.datum295.root Elkies28.K28Z027.datum296.root
    74711 74712 74713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum294 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum294 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum294 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum295 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum295 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum295 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum296 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum296 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum296 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146119) =
      [(74711, 2), (74712, 2), (74713, 2)])

/-- Fully split scalar CSR row 146120, above 948551. -/
theorem row_146120 : ordinaryPi (FullData.A.row (146120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 948551) := ⟨Elkies28.K28Z027.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146120 : Fin 149155) 948551
    Elkies28.K28Z027.datum297.translatedRoot Elkies28.K28Z027.datum298.translatedRoot Elkies28.K28Z027.datum299.translatedRoot
    Elkies28.K28Z027.datum297.exponent Elkies28.K28Z027.datum298.exponent Elkies28.K28Z027.datum299.exponent
    Elkies28.K28Z027.datum297.root Elkies28.K28Z027.datum298.root Elkies28.K28Z027.datum299.root
    74714 74715 74716
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum297 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum297 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum297 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum298 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum298 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum298 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum299 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum299 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum299 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74716, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146120) =
      [(74714, 2), (74715, 2), (74716, 2)])

/-- Fully split scalar CSR row 146121, above 948581. -/
theorem row_146121 : ordinaryPi (FullData.A.row (146121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 948581) := ⟨Elkies28.K28Z027.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146121 : Fin 149155) 948581
    Elkies28.K28Z027.datum301.translatedRoot Elkies28.K28Z027.datum302.translatedRoot Elkies28.K28Z027.datum303.translatedRoot
    Elkies28.K28Z027.datum301.exponent Elkies28.K28Z027.datum302.exponent Elkies28.K28Z027.datum303.exponent
    Elkies28.K28Z027.datum301.root Elkies28.K28Z027.datum302.root Elkies28.K28Z027.datum303.root
    74718 74719 74720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum301 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum301 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum301 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum302 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum302 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum302 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum303 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum303 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum303 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146121) =
      [(74718, 2), (74719, 2), (74720, 2)])

/-- Fully split scalar CSR row 146122, above 948797. -/
theorem row_146122 : ordinaryPi (FullData.A.row (146122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 948797) := ⟨Elkies28.K28Z027.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146122 : Fin 149155) 948797
    Elkies28.K28Z027.datum309.translatedRoot Elkies28.K28Z027.datum310.translatedRoot Elkies28.K28Z027.datum311.translatedRoot
    Elkies28.K28Z027.datum309.exponent Elkies28.K28Z027.datum310.exponent Elkies28.K28Z027.datum311.exponent
    Elkies28.K28Z027.datum309.root Elkies28.K28Z027.datum310.root Elkies28.K28Z027.datum311.root
    74726 74727 74728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum309 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum309 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum309 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum310 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum310 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum310 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum311 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum311 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum311 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146122) =
      [(74726, 2), (74727, 2), (74728, 2)])

/-- Fully split scalar CSR row 146123, above 949121. -/
theorem row_146123 : ordinaryPi (FullData.A.row (146123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949121) := ⟨Elkies28.K28Z027.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146123 : Fin 149155) 949121
    Elkies28.K28Z027.datum327.translatedRoot Elkies28.K28Z027.datum328.translatedRoot Elkies28.K28Z027.datum329.translatedRoot
    Elkies28.K28Z027.datum327.exponent Elkies28.K28Z027.datum328.exponent Elkies28.K28Z027.datum329.exponent
    Elkies28.K28Z027.datum327.root Elkies28.K28Z027.datum328.root Elkies28.K28Z027.datum329.root
    74744 74745 74746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum327 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum327 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum327 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum328 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum328 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum328 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum329 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum329 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum329 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146123) =
      [(74744, 2), (74745, 2), (74746, 2)])

/-- Fully split scalar CSR row 146124, above 949147. -/
theorem row_146124 : ordinaryPi (FullData.A.row (146124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949147) := ⟨Elkies28.K28Z027.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146124 : Fin 149155) 949147
    Elkies28.K28Z027.datum330.translatedRoot Elkies28.K28Z027.datum331.translatedRoot Elkies28.K28Z027.datum332.translatedRoot
    Elkies28.K28Z027.datum330.exponent Elkies28.K28Z027.datum331.exponent Elkies28.K28Z027.datum332.exponent
    Elkies28.K28Z027.datum330.root Elkies28.K28Z027.datum331.root Elkies28.K28Z027.datum332.root
    74747 74748 74749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum330 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum330 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum330 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum331 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum331 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum331 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum332 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum332 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum332 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146124) =
      [(74747, 2), (74748, 2), (74749, 2)])

/-- Fully split scalar CSR row 146125, above 949171. -/
theorem row_146125 : ordinaryPi (FullData.A.row (146125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949171) := ⟨Elkies28.K28Z027.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146125 : Fin 149155) 949171
    Elkies28.K28Z027.datum334.translatedRoot Elkies28.K28Z027.datum335.translatedRoot Elkies28.K28Z027.datum336.translatedRoot
    Elkies28.K28Z027.datum334.exponent Elkies28.K28Z027.datum335.exponent Elkies28.K28Z027.datum336.exponent
    Elkies28.K28Z027.datum334.root Elkies28.K28Z027.datum335.root Elkies28.K28Z027.datum336.root
    74751 74752 74753
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum334 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum334 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum334 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum335 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum335 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum335 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum336 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum336 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum336 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74753, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146125) =
      [(74751, 2), (74752, 2), (74753, 2)])

/-- Fully split scalar CSR row 146126, above 949261. -/
theorem row_146126 : ordinaryPi (FullData.A.row (146126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949261) := ⟨Elkies28.K28Z027.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146126 : Fin 149155) 949261
    Elkies28.K28Z027.datum340.translatedRoot Elkies28.K28Z027.datum341.translatedRoot Elkies28.K28Z027.datum342.translatedRoot
    Elkies28.K28Z027.datum340.exponent Elkies28.K28Z027.datum341.exponent Elkies28.K28Z027.datum342.exponent
    Elkies28.K28Z027.datum340.root Elkies28.K28Z027.datum341.root Elkies28.K28Z027.datum342.root
    74757 74758 74759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum340 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum340 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum340 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum341 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum341 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum341 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum342 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum342 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum342 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146126) =
      [(74757, 2), (74758, 2), (74759, 2)])

/-- Fully split scalar CSR row 146127, above 949387. -/
theorem row_146127 : ordinaryPi (FullData.A.row (146127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949387) := ⟨Elkies28.K28Z027.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146127 : Fin 149155) 949387
    Elkies28.K28Z027.datum344.translatedRoot Elkies28.K28Z027.datum345.translatedRoot Elkies28.K28Z027.datum346.translatedRoot
    Elkies28.K28Z027.datum344.exponent Elkies28.K28Z027.datum345.exponent Elkies28.K28Z027.datum346.exponent
    Elkies28.K28Z027.datum344.root Elkies28.K28Z027.datum345.root Elkies28.K28Z027.datum346.root
    74761 74762 74763
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum344 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum344 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum344 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum345 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum345 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum345 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum346 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum346 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum346 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74763, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146127) =
      [(74761, 2), (74762, 2), (74763, 2)])

/-- Fully split scalar CSR row 146128, above 949423. -/
theorem row_146128 : ordinaryPi (FullData.A.row (146128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949423) := ⟨Elkies28.K28Z027.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146128 : Fin 149155) 949423
    Elkies28.K28Z027.datum349.translatedRoot Elkies28.K28Z027.datum350.translatedRoot Elkies28.K28Z027.datum351.translatedRoot
    Elkies28.K28Z027.datum349.exponent Elkies28.K28Z027.datum350.exponent Elkies28.K28Z027.datum351.exponent
    Elkies28.K28Z027.datum349.root Elkies28.K28Z027.datum350.root Elkies28.K28Z027.datum351.root
    74766 74767 74768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum349 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum349 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum349 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum350 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum350 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum350 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum351 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum351 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum351 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146128) =
      [(74766, 2), (74767, 2), (74768, 2)])

/-- Fully split scalar CSR row 146129, above 949477. -/
theorem row_146129 : ordinaryPi (FullData.A.row (146129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949477) := ⟨Elkies28.K28Z027.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146129 : Fin 149155) 949477
    Elkies28.K28Z027.datum354.translatedRoot Elkies28.K28Z027.datum355.translatedRoot Elkies28.K28Z027.datum356.translatedRoot
    Elkies28.K28Z027.datum354.exponent Elkies28.K28Z027.datum355.exponent Elkies28.K28Z027.datum356.exponent
    Elkies28.K28Z027.datum354.root Elkies28.K28Z027.datum355.root Elkies28.K28Z027.datum356.root
    74771 74772 74773
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum354 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum354 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum354 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum355 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum355 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum355 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum356 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum356 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum356 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74773, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146129) =
      [(74771, 2), (74772, 2), (74773, 2)])

/-- Fully split scalar CSR row 146130, above 949633. -/
theorem row_146130 : ordinaryPi (FullData.A.row (146130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949633) := ⟨Elkies28.K28Z027.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146130 : Fin 149155) 949633
    Elkies28.K28Z027.datum362.translatedRoot Elkies28.K28Z027.datum363.translatedRoot Elkies28.K28Z027.datum364.translatedRoot
    Elkies28.K28Z027.datum362.exponent Elkies28.K28Z027.datum363.exponent Elkies28.K28Z027.datum364.exponent
    Elkies28.K28Z027.datum362.root Elkies28.K28Z027.datum363.root Elkies28.K28Z027.datum364.root
    74779 74780 74781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum362 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum362 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum362 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum363 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum363 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum363 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum364 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum364 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum364 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146130) =
      [(74779, 2), (74780, 2), (74781, 2)])

/-- Fully split scalar CSR row 146131, above 949651. -/
theorem row_146131 : ordinaryPi (FullData.A.row (146131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949651) := ⟨Elkies28.K28Z027.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146131 : Fin 149155) 949651
    Elkies28.K28Z027.datum366.translatedRoot Elkies28.K28Z027.datum367.translatedRoot Elkies28.K28Z027.datum368.translatedRoot
    Elkies28.K28Z027.datum366.exponent Elkies28.K28Z027.datum367.exponent Elkies28.K28Z027.datum368.exponent
    Elkies28.K28Z027.datum366.root Elkies28.K28Z027.datum367.root Elkies28.K28Z027.datum368.root
    74783 74784 74785
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum366 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum366 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum366 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum367 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum367 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum367 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum368 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum368 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum368 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74785, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146131) =
      [(74783, 2), (74784, 2), (74785, 2)])

/-- Fully split scalar CSR row 146132, above 949699. -/
theorem row_146132 : ordinaryPi (FullData.A.row (146132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949699) := ⟨Elkies28.K28Z027.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146132 : Fin 149155) 949699
    Elkies28.K28Z027.datum372.translatedRoot Elkies28.K28Z027.datum373.translatedRoot Elkies28.K28Z027.datum374.translatedRoot
    Elkies28.K28Z027.datum372.exponent Elkies28.K28Z027.datum373.exponent Elkies28.K28Z027.datum374.exponent
    Elkies28.K28Z027.datum372.root Elkies28.K28Z027.datum373.root Elkies28.K28Z027.datum374.root
    74789 74790 74791
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum372 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum372 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum372 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum373 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum373 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum373 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum374 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum374 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum374 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74791, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146132) =
      [(74789, 2), (74790, 2), (74791, 2)])

/-- Fully split scalar CSR row 146133, above 949733. -/
theorem row_146133 : ordinaryPi (FullData.A.row (146133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949733) := ⟨Elkies28.K28Z027.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146133 : Fin 149155) 949733
    Elkies28.K28Z027.datum375.translatedRoot Elkies28.K28Z027.datum376.translatedRoot Elkies28.K28Z027.datum377.translatedRoot
    Elkies28.K28Z027.datum375.exponent Elkies28.K28Z027.datum376.exponent Elkies28.K28Z027.datum377.exponent
    Elkies28.K28Z027.datum375.root Elkies28.K28Z027.datum376.root Elkies28.K28Z027.datum377.root
    74792 74793 74794
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum375 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum375 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum375 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum376 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum376 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum376 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum377 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum377 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum377 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74794, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146133) =
      [(74792, 2), (74793, 2), (74794, 2)])

/-- Fully split scalar CSR row 146134, above 949771. -/
theorem row_146134 : ordinaryPi (FullData.A.row (146134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949771) := ⟨Elkies28.K28Z027.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146134 : Fin 149155) 949771
    Elkies28.K28Z027.datum378.translatedRoot Elkies28.K28Z027.datum379.translatedRoot Elkies28.K28Z027.datum380.translatedRoot
    Elkies28.K28Z027.datum378.exponent Elkies28.K28Z027.datum379.exponent Elkies28.K28Z027.datum380.exponent
    Elkies28.K28Z027.datum378.root Elkies28.K28Z027.datum379.root Elkies28.K28Z027.datum380.root
    74795 74796 74797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum378 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum378 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum378 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum379 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum379 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum379 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum380 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum380 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum380 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146134) =
      [(74795, 2), (74796, 2), (74797, 2)])

/-- Fully split scalar CSR row 146135, above 949777. -/
theorem row_146135 : ordinaryPi (FullData.A.row (146135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949777) := ⟨Elkies28.K28Z027.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146135 : Fin 149155) 949777
    Elkies28.K28Z027.datum381.translatedRoot Elkies28.K28Z027.datum382.translatedRoot Elkies28.K28Z027.datum383.translatedRoot
    Elkies28.K28Z027.datum381.exponent Elkies28.K28Z027.datum382.exponent Elkies28.K28Z027.datum383.exponent
    Elkies28.K28Z027.datum381.root Elkies28.K28Z027.datum382.root Elkies28.K28Z027.datum383.root
    74798 74799 74800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum381 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum381 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum381 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum382 ∈ Elkies28.K28C373.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum382 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum382 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum383 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum383 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum383 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146135) =
      [(74798, 2), (74799, 2), (74800, 2)])

/-- Fully split scalar CSR row 146136, above 949957. -/
theorem row_146136 : ordinaryPi (FullData.A.row (146136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949957) := ⟨Elkies28.K28Z027.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146136 : Fin 149155) 949957
    Elkies28.K28Z027.datum387.translatedRoot Elkies28.K28Z027.datum388.translatedRoot Elkies28.K28Z027.datum389.translatedRoot
    Elkies28.K28Z027.datum387.exponent Elkies28.K28Z027.datum388.exponent Elkies28.K28Z027.datum389.exponent
    Elkies28.K28Z027.datum387.root Elkies28.K28Z027.datum388.root Elkies28.K28Z027.datum389.root
    74804 74805 74806
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum387 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum387 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum387 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum388 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum388 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum388 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum389 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum389 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum389 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74806, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146136) =
      [(74804, 2), (74805, 2), (74806, 2)])

/-- Fully split scalar CSR row 146137, above 949961. -/
theorem row_146137 : ordinaryPi (FullData.A.row (146137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 949961) := ⟨Elkies28.K28Z027.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146137 : Fin 149155) 949961
    Elkies28.K28Z027.datum390.translatedRoot Elkies28.K28Z027.datum391.translatedRoot Elkies28.K28Z027.datum392.translatedRoot
    Elkies28.K28Z027.datum390.exponent Elkies28.K28Z027.datum391.exponent Elkies28.K28Z027.datum392.exponent
    Elkies28.K28Z027.datum390.root Elkies28.K28Z027.datum391.root Elkies28.K28Z027.datum392.root
    74807 74808 74809
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum390 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum390 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum390 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum391 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum391 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum391 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum392 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum392 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum392 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74809, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146137) =
      [(74807, 2), (74808, 2), (74809, 2)])

/-- Fully split scalar CSR row 146138, above 950029. -/
theorem row_146138 : ordinaryPi (FullData.A.row (146138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 950029) := ⟨Elkies28.K28Z027.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146138 : Fin 149155) 950029
    Elkies28.K28Z027.datum396.translatedRoot Elkies28.K28Z027.datum397.translatedRoot Elkies28.K28Z027.datum398.translatedRoot
    Elkies28.K28Z027.datum396.exponent Elkies28.K28Z027.datum397.exponent Elkies28.K28Z027.datum398.exponent
    Elkies28.K28Z027.datum396.root Elkies28.K28Z027.datum397.root Elkies28.K28Z027.datum398.root
    74813 74814 74815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum396 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum396 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum396 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum397 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum397 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum397 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum398 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum398 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum398 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146138) =
      [(74813, 2), (74814, 2), (74815, 2)])

/-- Fully split scalar CSR row 146139, above 950149. -/
theorem row_146139 : ordinaryPi (FullData.A.row (146139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 950149) := ⟨Elkies28.K28Z027.datum403.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146139 : Fin 149155) 950149
    Elkies28.K28Z027.datum403.translatedRoot Elkies28.K28Z027.datum404.translatedRoot Elkies28.K28Z027.datum405.translatedRoot
    Elkies28.K28Z027.datum403.exponent Elkies28.K28Z027.datum404.exponent Elkies28.K28Z027.datum405.exponent
    Elkies28.K28Z027.datum403.root Elkies28.K28Z027.datum404.root Elkies28.K28Z027.datum405.root
    74820 74821 74822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum403 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum403 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum403 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum404 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum404 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum404 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum405 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum405 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum405 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146139) =
      [(74820, 2), (74821, 2), (74822, 2)])

/-- Fully split scalar CSR row 146140, above 950179. -/
theorem row_146140 : ordinaryPi (FullData.A.row (146140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 950179) := ⟨Elkies28.K28Z027.datum407.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146140 : Fin 149155) 950179
    Elkies28.K28Z027.datum407.translatedRoot Elkies28.K28Z027.datum408.translatedRoot Elkies28.K28Z027.datum409.translatedRoot
    Elkies28.K28Z027.datum407.exponent Elkies28.K28Z027.datum408.exponent Elkies28.K28Z027.datum409.exponent
    Elkies28.K28Z027.datum407.root Elkies28.K28Z027.datum408.root Elkies28.K28Z027.datum409.root
    74824 74825 74826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum407 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum407 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum407 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum408 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum408 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum408 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum409 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum409 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum409 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146140) =
      [(74824, 2), (74825, 2), (74826, 2)])

/-- Fully split scalar CSR row 146141, above 950269. -/
theorem row_146141 : ordinaryPi (FullData.A.row (146141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 950269) := ⟨Elkies28.K28Z027.datum416.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146141 : Fin 149155) 950269
    Elkies28.K28Z027.datum416.translatedRoot Elkies28.K28Z027.datum417.translatedRoot Elkies28.K28Z027.datum418.translatedRoot
    Elkies28.K28Z027.datum416.exponent Elkies28.K28Z027.datum417.exponent Elkies28.K28Z027.datum418.exponent
    Elkies28.K28Z027.datum416.root Elkies28.K28Z027.datum417.root Elkies28.K28Z027.datum418.root
    74833 74834 74835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum416 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum416 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum416 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum417 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum417 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum417 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum418 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum418 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum418 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146141) =
      [(74833, 2), (74834, 2), (74835, 2)])

/-- Fully split scalar CSR row 146142, above 950363. -/
theorem row_146142 : ordinaryPi (FullData.A.row (146142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 950363) := ⟨Elkies28.K28Z027.datum422.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146142 : Fin 149155) 950363
    Elkies28.K28Z027.datum422.translatedRoot Elkies28.K28Z027.datum423.translatedRoot Elkies28.K28Z027.datum424.translatedRoot
    Elkies28.K28Z027.datum422.exponent Elkies28.K28Z027.datum423.exponent Elkies28.K28Z027.datum424.exponent
    Elkies28.K28Z027.datum422.root Elkies28.K28Z027.datum423.root Elkies28.K28Z027.datum424.root
    74839 74840 74841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum422 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum422 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum422 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum423 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum423 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum423 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum424 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum424 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum424 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146142) =
      [(74839, 2), (74840, 2), (74841, 2)])

/-- Fully split scalar CSR row 146143, above 950423. -/
theorem row_146143 : ordinaryPi (FullData.A.row (146143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 950423) := ⟨Elkies28.K28Z027.datum427.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146143 : Fin 149155) 950423
    Elkies28.K28Z027.datum427.translatedRoot Elkies28.K28Z027.datum428.translatedRoot Elkies28.K28Z027.datum429.translatedRoot
    Elkies28.K28Z027.datum427.exponent Elkies28.K28Z027.datum428.exponent Elkies28.K28Z027.datum429.exponent
    Elkies28.K28Z027.datum427.root Elkies28.K28Z027.datum428.root Elkies28.K28Z027.datum429.root
    74844 74845 74846
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum427 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum427 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum427 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum428 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum428 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum428 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum429 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum429 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum429 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74846, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146143) =
      [(74844, 2), (74845, 2), (74846, 2)])

/-- Fully split scalar CSR row 146144, above 950479. -/
theorem row_146144 : ordinaryPi (FullData.A.row (146144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 950479) := ⟨Elkies28.K28Z027.datum432.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146144 : Fin 149155) 950479
    Elkies28.K28Z027.datum432.translatedRoot Elkies28.K28Z027.datum433.translatedRoot Elkies28.K28Z027.datum434.translatedRoot
    Elkies28.K28Z027.datum432.exponent Elkies28.K28Z027.datum433.exponent Elkies28.K28Z027.datum434.exponent
    Elkies28.K28Z027.datum432.root Elkies28.K28Z027.datum433.root Elkies28.K28Z027.datum434.root
    74849 74850 74851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum432 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum432 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum432 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum433 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum433 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum433 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum434 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum434 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum434 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146144) =
      [(74849, 2), (74850, 2), (74851, 2)])

/-- Fully split scalar CSR row 146145, above 950507. -/
theorem row_146145 : ordinaryPi (FullData.A.row (146145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 950507) := ⟨Elkies28.K28Z027.datum436.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146145 : Fin 149155) 950507
    Elkies28.K28Z027.datum436.translatedRoot Elkies28.K28Z027.datum437.translatedRoot Elkies28.K28Z027.datum438.translatedRoot
    Elkies28.K28Z027.datum436.exponent Elkies28.K28Z027.datum437.exponent Elkies28.K28Z027.datum438.exponent
    Elkies28.K28Z027.datum436.root Elkies28.K28Z027.datum437.root Elkies28.K28Z027.datum438.root
    74853 74854 74855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum436 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum436 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum436 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum437 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum437 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum437 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum438 ∈ Elkies28.K28C374.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum438 ∈ Elkies28.K28T00N046.rawData := by
        rw [Elkies28.K28T00N046.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum438 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨74855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146145) =
      [(74853, 2), (74854, 2), (74855, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
