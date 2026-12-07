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
/-- Fully split scalar CSR row 148946, above 1184171. -/
theorem row_148946 : ordinaryPi (FullData.A.row (148946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1184171) := ⟨Elkies28.K28Z044.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148946 : Fin 149155) 1184171
    Elkies28.K28Z044.datum229.translatedRoot Elkies28.K28Z044.datum230.translatedRoot Elkies28.K28Z044.datum231.translatedRoot
    Elkies28.K28Z044.datum229.exponent Elkies28.K28Z044.datum230.exponent Elkies28.K28Z044.datum231.exponent
    Elkies28.K28Z044.datum229.root Elkies28.K28Z044.datum230.root Elkies28.K28Z044.datum231.root
    91646 91647 91648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum229 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum229 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum229 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum230 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum230 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum230 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum231 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum231 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum231 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148946) =
      [(91646, 2), (91647, 2), (91648, 2)])

/-- Fully split scalar CSR row 148947, above 1184329. -/
theorem row_148947 : ordinaryPi (FullData.A.row (148947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1184329) := ⟨Elkies28.K28Z044.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148947 : Fin 149155) 1184329
    Elkies28.K28Z044.datum239.translatedRoot Elkies28.K28Z044.datum240.translatedRoot Elkies28.K28Z044.datum241.translatedRoot
    Elkies28.K28Z044.datum239.exponent Elkies28.K28Z044.datum240.exponent Elkies28.K28Z044.datum241.exponent
    Elkies28.K28Z044.datum239.root Elkies28.K28Z044.datum240.root Elkies28.K28Z044.datum241.root
    91656 91657 91658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum239 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum239 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum239 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum240 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum240 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum240 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum241 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum241 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum241 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148947) =
      [(91656, 2), (91657, 2), (91658, 2)])

/-- Fully split scalar CSR row 148948, above 1184429. -/
theorem row_148948 : ordinaryPi (FullData.A.row (148948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1184429) := ⟨Elkies28.K28Z044.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148948 : Fin 149155) 1184429
    Elkies28.K28Z044.datum250.translatedRoot Elkies28.K28Z044.datum251.translatedRoot Elkies28.K28Z044.datum252.translatedRoot
    Elkies28.K28Z044.datum250.exponent Elkies28.K28Z044.datum251.exponent Elkies28.K28Z044.datum252.exponent
    Elkies28.K28Z044.datum250.root Elkies28.K28Z044.datum251.root Elkies28.K28Z044.datum252.root
    91667 91668 91669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum250 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum250 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum250 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum251 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum251 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum251 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum252 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum252 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum252 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148948) =
      [(91667, 2), (91668, 2), (91669, 2)])

/-- Fully split scalar CSR row 148949, above 1184527. -/
theorem row_148949 : ordinaryPi (FullData.A.row (148949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1184527) := ⟨Elkies28.K28Z044.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148949 : Fin 149155) 1184527
    Elkies28.K28Z044.datum259.translatedRoot Elkies28.K28Z044.datum260.translatedRoot Elkies28.K28Z044.datum261.translatedRoot
    Elkies28.K28Z044.datum259.exponent Elkies28.K28Z044.datum260.exponent Elkies28.K28Z044.datum261.exponent
    Elkies28.K28Z044.datum259.root Elkies28.K28Z044.datum260.root Elkies28.K28Z044.datum261.root
    91676 91677 91678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum259 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum259 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum259 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum260 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum260 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum260 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum261 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum261 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum261 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148949) =
      [(91676, 2), (91677, 2), (91678, 2)])

/-- Fully split scalar CSR row 148950, above 1184867. -/
theorem row_148950 : ordinaryPi (FullData.A.row (148950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1184867) := ⟨Elkies28.K28Z044.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148950 : Fin 149155) 1184867
    Elkies28.K28Z044.datum274.translatedRoot Elkies28.K28Z044.datum275.translatedRoot Elkies28.K28Z044.datum276.translatedRoot
    Elkies28.K28Z044.datum274.exponent Elkies28.K28Z044.datum275.exponent Elkies28.K28Z044.datum276.exponent
    Elkies28.K28Z044.datum274.root Elkies28.K28Z044.datum275.root Elkies28.K28Z044.datum276.root
    91691 91692 91693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum274 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum274 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum274 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum275 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum275 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum275 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum276 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum276 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum276 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148950) =
      [(91691, 2), (91692, 2), (91693, 2)])

/-- Fully split scalar CSR row 148951, above 1184881. -/
theorem row_148951 : ordinaryPi (FullData.A.row (148951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1184881) := ⟨Elkies28.K28Z044.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148951 : Fin 149155) 1184881
    Elkies28.K28Z044.datum277.translatedRoot Elkies28.K28Z044.datum278.translatedRoot Elkies28.K28Z044.datum279.translatedRoot
    Elkies28.K28Z044.datum277.exponent Elkies28.K28Z044.datum278.exponent Elkies28.K28Z044.datum279.exponent
    Elkies28.K28Z044.datum277.root Elkies28.K28Z044.datum278.root Elkies28.K28Z044.datum279.root
    91694 91695 91696
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum277 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum277 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum277 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum278 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum278 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum278 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum279 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum279 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum279 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91696, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148951) =
      [(91694, 2), (91695, 2), (91696, 2)])

/-- Fully split scalar CSR row 148952, above 1185071. -/
theorem row_148952 : ordinaryPi (FullData.A.row (148952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185071) := ⟨Elkies28.K28Z044.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148952 : Fin 149155) 1185071
    Elkies28.K28Z044.datum291.translatedRoot Elkies28.K28Z044.datum292.translatedRoot Elkies28.K28Z044.datum293.translatedRoot
    Elkies28.K28Z044.datum291.exponent Elkies28.K28Z044.datum292.exponent Elkies28.K28Z044.datum293.exponent
    Elkies28.K28Z044.datum291.root Elkies28.K28Z044.datum292.root Elkies28.K28Z044.datum293.root
    91708 91709 91710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum291 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum291 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum291 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum292 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum292 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum292 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum293 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum293 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum293 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148952) =
      [(91708, 2), (91709, 2), (91710, 2)])

/-- Fully split scalar CSR row 148953, above 1185103. -/
theorem row_148953 : ordinaryPi (FullData.A.row (148953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185103) := ⟨Elkies28.K28Z044.datum296.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148953 : Fin 149155) 1185103
    Elkies28.K28Z044.datum296.translatedRoot Elkies28.K28Z044.datum297.translatedRoot Elkies28.K28Z044.datum298.translatedRoot
    Elkies28.K28Z044.datum296.exponent Elkies28.K28Z044.datum297.exponent Elkies28.K28Z044.datum298.exponent
    Elkies28.K28Z044.datum296.root Elkies28.K28Z044.datum297.root Elkies28.K28Z044.datum298.root
    91713 91714 91715
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum296 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum296 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum296 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum297 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum297 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum297 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum298 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum298 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum298 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91715, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148953) =
      [(91713, 2), (91714, 2), (91715, 2)])

/-- Fully split scalar CSR row 148954, above 1185313. -/
theorem row_148954 : ordinaryPi (FullData.A.row (148954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185313) := ⟨Elkies28.K28Z044.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148954 : Fin 149155) 1185313
    Elkies28.K28Z044.datum307.translatedRoot Elkies28.K28Z044.datum308.translatedRoot Elkies28.K28Z044.datum309.translatedRoot
    Elkies28.K28Z044.datum307.exponent Elkies28.K28Z044.datum308.exponent Elkies28.K28Z044.datum309.exponent
    Elkies28.K28Z044.datum307.root Elkies28.K28Z044.datum308.root Elkies28.K28Z044.datum309.root
    91724 91725 91726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum307 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum307 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum307 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum308 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum308 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum308 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum309 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum309 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum309 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148954) =
      [(91724, 2), (91725, 2), (91726, 2)])

/-- Fully split scalar CSR row 148955, above 1185337. -/
theorem row_148955 : ordinaryPi (FullData.A.row (148955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185337) := ⟨Elkies28.K28Z044.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148955 : Fin 149155) 1185337
    Elkies28.K28Z044.datum311.translatedRoot Elkies28.K28Z044.datum312.translatedRoot Elkies28.K28Z044.datum313.translatedRoot
    Elkies28.K28Z044.datum311.exponent Elkies28.K28Z044.datum312.exponent Elkies28.K28Z044.datum313.exponent
    Elkies28.K28Z044.datum311.root Elkies28.K28Z044.datum312.root Elkies28.K28Z044.datum313.root
    91728 91729 91730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum311 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum311 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum311 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum312 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum312 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum312 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum313 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum313 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum313 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148955) =
      [(91728, 2), (91729, 2), (91730, 2)])

/-- Fully split scalar CSR row 148956, above 1185493. -/
theorem row_148956 : ordinaryPi (FullData.A.row (148956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185493) := ⟨Elkies28.K28Z044.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148956 : Fin 149155) 1185493
    Elkies28.K28Z044.datum320.translatedRoot Elkies28.K28Z044.datum321.translatedRoot Elkies28.K28Z044.datum322.translatedRoot
    Elkies28.K28Z044.datum320.exponent Elkies28.K28Z044.datum321.exponent Elkies28.K28Z044.datum322.exponent
    Elkies28.K28Z044.datum320.root Elkies28.K28Z044.datum321.root Elkies28.K28Z044.datum322.root
    91737 91738 91739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum320 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum320 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum320 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum321 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum321 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum321 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum322 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum322 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum322 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148956) =
      [(91737, 2), (91738, 2), (91739, 2)])

/-- Fully split scalar CSR row 148957, above 1185637. -/
theorem row_148957 : ordinaryPi (FullData.A.row (148957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185637) := ⟨Elkies28.K28Z044.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148957 : Fin 149155) 1185637
    Elkies28.K28Z044.datum328.translatedRoot Elkies28.K28Z044.datum329.translatedRoot Elkies28.K28Z044.datum330.translatedRoot
    Elkies28.K28Z044.datum328.exponent Elkies28.K28Z044.datum329.exponent Elkies28.K28Z044.datum330.exponent
    Elkies28.K28Z044.datum328.root Elkies28.K28Z044.datum329.root Elkies28.K28Z044.datum330.root
    91745 91746 91747
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum328 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum328 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum328 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum329 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum329 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum329 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum330 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum330 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum330 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91747, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148957) =
      [(91745, 2), (91746, 2), (91747, 2)])

/-- Fully split scalar CSR row 148958, above 1185661. -/
theorem row_148958 : ordinaryPi (FullData.A.row (148958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185661) := ⟨Elkies28.K28Z044.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148958 : Fin 149155) 1185661
    Elkies28.K28Z044.datum333.translatedRoot Elkies28.K28Z044.datum334.translatedRoot Elkies28.K28Z044.datum335.translatedRoot
    Elkies28.K28Z044.datum333.exponent Elkies28.K28Z044.datum334.exponent Elkies28.K28Z044.datum335.exponent
    Elkies28.K28Z044.datum333.root Elkies28.K28Z044.datum334.root Elkies28.K28Z044.datum335.root
    91750 91751 91752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum333 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum333 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum333 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum334 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum334 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum334 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum335 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum335 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum335 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148958) =
      [(91750, 2), (91751, 2), (91752, 2)])

/-- Fully split scalar CSR row 148959, above 1185677. -/
theorem row_148959 : ordinaryPi (FullData.A.row (148959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185677) := ⟨Elkies28.K28Z044.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148959 : Fin 149155) 1185677
    Elkies28.K28Z044.datum336.translatedRoot Elkies28.K28Z044.datum337.translatedRoot Elkies28.K28Z044.datum338.translatedRoot
    Elkies28.K28Z044.datum336.exponent Elkies28.K28Z044.datum337.exponent Elkies28.K28Z044.datum338.exponent
    Elkies28.K28Z044.datum336.root Elkies28.K28Z044.datum337.root Elkies28.K28Z044.datum338.root
    91753 91754 91755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum336 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum336 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum336 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum337 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum337 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum337 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum338 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum338 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum338 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148959) =
      [(91753, 2), (91754, 2), (91755, 2)])

/-- Fully split scalar CSR row 148960, above 1185683. -/
theorem row_148960 : ordinaryPi (FullData.A.row (148960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185683) := ⟨Elkies28.K28Z044.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148960 : Fin 149155) 1185683
    Elkies28.K28Z044.datum339.translatedRoot Elkies28.K28Z044.datum340.translatedRoot Elkies28.K28Z044.datum341.translatedRoot
    Elkies28.K28Z044.datum339.exponent Elkies28.K28Z044.datum340.exponent Elkies28.K28Z044.datum341.exponent
    Elkies28.K28Z044.datum339.root Elkies28.K28Z044.datum340.root Elkies28.K28Z044.datum341.root
    91756 91757 91758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum339 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum339 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum339 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum340 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum340 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum340 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum341 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum341 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum341 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148960) =
      [(91756, 2), (91757, 2), (91758, 2)])

/-- Fully split scalar CSR row 148961, above 1185703. -/
theorem row_148961 : ordinaryPi (FullData.A.row (148961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185703) := ⟨Elkies28.K28Z044.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148961 : Fin 149155) 1185703
    Elkies28.K28Z044.datum343.translatedRoot Elkies28.K28Z044.datum344.translatedRoot Elkies28.K28Z044.datum345.translatedRoot
    Elkies28.K28Z044.datum343.exponent Elkies28.K28Z044.datum344.exponent Elkies28.K28Z044.datum345.exponent
    Elkies28.K28Z044.datum343.root Elkies28.K28Z044.datum344.root Elkies28.K28Z044.datum345.root
    91760 91761 91762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum343 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum343 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum343 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum344 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum344 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum344 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum345 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum345 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum345 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148961) =
      [(91760, 2), (91761, 2), (91762, 2)])

/-- Fully split scalar CSR row 148962, above 1185883. -/
theorem row_148962 : ordinaryPi (FullData.A.row (148962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185883) := ⟨Elkies28.K28Z044.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148962 : Fin 149155) 1185883
    Elkies28.K28Z044.datum354.translatedRoot Elkies28.K28Z044.datum355.translatedRoot Elkies28.K28Z044.datum356.translatedRoot
    Elkies28.K28Z044.datum354.exponent Elkies28.K28Z044.datum355.exponent Elkies28.K28Z044.datum356.exponent
    Elkies28.K28Z044.datum354.root Elkies28.K28Z044.datum355.root Elkies28.K28Z044.datum356.root
    91771 91772 91773
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum354 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum354 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum354 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum355 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum355 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum355 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum356 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum356 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum356 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91773, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148962) =
      [(91771, 2), (91772, 2), (91773, 2)])

/-- Fully split scalar CSR row 148963, above 1185889. -/
theorem row_148963 : ordinaryPi (FullData.A.row (148963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185889) := ⟨Elkies28.K28Z044.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148963 : Fin 149155) 1185889
    Elkies28.K28Z044.datum357.translatedRoot Elkies28.K28Z044.datum358.translatedRoot Elkies28.K28Z044.datum359.translatedRoot
    Elkies28.K28Z044.datum357.exponent Elkies28.K28Z044.datum358.exponent Elkies28.K28Z044.datum359.exponent
    Elkies28.K28Z044.datum357.root Elkies28.K28Z044.datum358.root Elkies28.K28Z044.datum359.root
    91774 91775 91776
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum357 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum357 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum357 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum358 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum358 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum358 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum359 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum359 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum359 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91776, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148963) =
      [(91774, 2), (91775, 2), (91776, 2)])

/-- Fully split scalar CSR row 148964, above 1185893. -/
theorem row_148964 : ordinaryPi (FullData.A.row (148964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185893) := ⟨Elkies28.K28Z044.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148964 : Fin 149155) 1185893
    Elkies28.K28Z044.datum360.translatedRoot Elkies28.K28Z044.datum361.translatedRoot Elkies28.K28Z044.datum362.translatedRoot
    Elkies28.K28Z044.datum360.exponent Elkies28.K28Z044.datum361.exponent Elkies28.K28Z044.datum362.exponent
    Elkies28.K28Z044.datum360.root Elkies28.K28Z044.datum361.root Elkies28.K28Z044.datum362.root
    91777 91778 91779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum360 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum360 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum360 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum361 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum361 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum361 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum362 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum362 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum362 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148964) =
      [(91777, 2), (91778, 2), (91779, 2)])

/-- Fully split scalar CSR row 148965, above 1185907. -/
theorem row_148965 : ordinaryPi (FullData.A.row (148965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185907) := ⟨Elkies28.K28Z044.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148965 : Fin 149155) 1185907
    Elkies28.K28Z044.datum363.translatedRoot Elkies28.K28Z044.datum364.translatedRoot Elkies28.K28Z044.datum365.translatedRoot
    Elkies28.K28Z044.datum363.exponent Elkies28.K28Z044.datum364.exponent Elkies28.K28Z044.datum365.exponent
    Elkies28.K28Z044.datum363.root Elkies28.K28Z044.datum364.root Elkies28.K28Z044.datum365.root
    91780 91781 91782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum363 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum363 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum363 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum364 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum364 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum364 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum365 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum365 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum365 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148965) =
      [(91780, 2), (91781, 2), (91782, 2)])

/-- Fully split scalar CSR row 148966, above 1185929. -/
theorem row_148966 : ordinaryPi (FullData.A.row (148966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1185929) := ⟨Elkies28.K28Z044.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148966 : Fin 149155) 1185929
    Elkies28.K28Z044.datum366.translatedRoot Elkies28.K28Z044.datum367.translatedRoot Elkies28.K28Z044.datum368.translatedRoot
    Elkies28.K28Z044.datum366.exponent Elkies28.K28Z044.datum367.exponent Elkies28.K28Z044.datum368.exponent
    Elkies28.K28Z044.datum366.root Elkies28.K28Z044.datum367.root Elkies28.K28Z044.datum368.root
    91783 91784 91785
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum366 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum366 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum366 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum367 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum367 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum367 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum368 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum368 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum368 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91785, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148966) =
      [(91783, 2), (91784, 2), (91785, 2)])

/-- Fully split scalar CSR row 148967, above 1186067. -/
theorem row_148967 : ordinaryPi (FullData.A.row (148967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186067) := ⟨Elkies28.K28Z044.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148967 : Fin 149155) 1186067
    Elkies28.K28Z044.datum374.translatedRoot Elkies28.K28Z044.datum375.translatedRoot Elkies28.K28Z044.datum376.translatedRoot
    Elkies28.K28Z044.datum374.exponent Elkies28.K28Z044.datum375.exponent Elkies28.K28Z044.datum376.exponent
    Elkies28.K28Z044.datum374.root Elkies28.K28Z044.datum375.root Elkies28.K28Z044.datum376.root
    91791 91792 91793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum374 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum374 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum374 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum375 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum375 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum375 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum376 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum376 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum376 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148967) =
      [(91791, 2), (91792, 2), (91793, 2)])

/-- Fully split scalar CSR row 148968, above 1186169. -/
theorem row_148968 : ordinaryPi (FullData.A.row (148968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186169) := ⟨Elkies28.K28Z044.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148968 : Fin 149155) 1186169
    Elkies28.K28Z044.datum381.translatedRoot Elkies28.K28Z044.datum382.translatedRoot Elkies28.K28Z044.datum383.translatedRoot
    Elkies28.K28Z044.datum381.exponent Elkies28.K28Z044.datum382.exponent Elkies28.K28Z044.datum383.exponent
    Elkies28.K28Z044.datum381.root Elkies28.K28Z044.datum382.root Elkies28.K28Z044.datum383.root
    91798 91799 91800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum381 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum381 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum381 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum382 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum382 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum382 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum383 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum383 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum383 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148968) =
      [(91798, 2), (91799, 2), (91800, 2)])

/-- Fully split scalar CSR row 148969, above 1186231. -/
theorem row_148969 : ordinaryPi (FullData.A.row (148969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186231) := ⟨Elkies28.K28Z044.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148969 : Fin 149155) 1186231
    Elkies28.K28Z044.datum384.translatedRoot Elkies28.K28Z044.datum385.translatedRoot Elkies28.K28Z044.datum386.translatedRoot
    Elkies28.K28Z044.datum384.exponent Elkies28.K28Z044.datum385.exponent Elkies28.K28Z044.datum386.exponent
    Elkies28.K28Z044.datum384.root Elkies28.K28Z044.datum385.root Elkies28.K28Z044.datum386.root
    91801 91802 91803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum384 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum384 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum384 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum385 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum385 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum385 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum386 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum386 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum386 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148969) =
      [(91801, 2), (91802, 2), (91803, 2)])

/-- Fully split scalar CSR row 148970, above 1186249. -/
theorem row_148970 : ordinaryPi (FullData.A.row (148970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186249) := ⟨Elkies28.K28Z044.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148970 : Fin 149155) 1186249
    Elkies28.K28Z044.datum387.translatedRoot Elkies28.K28Z044.datum388.translatedRoot Elkies28.K28Z044.datum389.translatedRoot
    Elkies28.K28Z044.datum387.exponent Elkies28.K28Z044.datum388.exponent Elkies28.K28Z044.datum389.exponent
    Elkies28.K28Z044.datum387.root Elkies28.K28Z044.datum388.root Elkies28.K28Z044.datum389.root
    91804 91805 91806
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum387 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum387 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum387 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum388 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum388 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum388 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum389 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum389 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum389 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91806, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148970) =
      [(91804, 2), (91805, 2), (91806, 2)])

/-- Fully split scalar CSR row 148971, above 1186291. -/
theorem row_148971 : ordinaryPi (FullData.A.row (148971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186291) := ⟨Elkies28.K28Z044.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148971 : Fin 149155) 1186291
    Elkies28.K28Z044.datum391.translatedRoot Elkies28.K28Z044.datum392.translatedRoot Elkies28.K28Z044.datum393.translatedRoot
    Elkies28.K28Z044.datum391.exponent Elkies28.K28Z044.datum392.exponent Elkies28.K28Z044.datum393.exponent
    Elkies28.K28Z044.datum391.root Elkies28.K28Z044.datum392.root Elkies28.K28Z044.datum393.root
    91808 91809 91810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum391 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum391 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum391 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum392 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum392 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum392 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum393 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum393 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum393 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148971) =
      [(91808, 2), (91809, 2), (91810, 2)])

/-- Fully split scalar CSR row 148972, above 1186403. -/
theorem row_148972 : ordinaryPi (FullData.A.row (148972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186403) := ⟨Elkies28.K28Z044.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148972 : Fin 149155) 1186403
    Elkies28.K28Z044.datum397.translatedRoot Elkies28.K28Z044.datum398.translatedRoot Elkies28.K28Z044.datum399.translatedRoot
    Elkies28.K28Z044.datum397.exponent Elkies28.K28Z044.datum398.exponent Elkies28.K28Z044.datum399.exponent
    Elkies28.K28Z044.datum397.root Elkies28.K28Z044.datum398.root Elkies28.K28Z044.datum399.root
    91814 91815 91816
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum397 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum397 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum397 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum398 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum398 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum398 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum399 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum399 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum399 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91816, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148972) =
      [(91814, 2), (91815, 2), (91816, 2)])

/-- Fully split scalar CSR row 148973, above 1186517. -/
theorem row_148973 : ordinaryPi (FullData.A.row (148973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186517) := ⟨Elkies28.K28Z044.datum404.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148973 : Fin 149155) 1186517
    Elkies28.K28Z044.datum404.translatedRoot Elkies28.K28Z044.datum405.translatedRoot Elkies28.K28Z044.datum406.translatedRoot
    Elkies28.K28Z044.datum404.exponent Elkies28.K28Z044.datum405.exponent Elkies28.K28Z044.datum406.exponent
    Elkies28.K28Z044.datum404.root Elkies28.K28Z044.datum405.root Elkies28.K28Z044.datum406.root
    91821 91822 91823
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum404 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum404 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum404 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum405 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum405 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum405 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum406 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum406 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum406 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91823, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148973) =
      [(91821, 2), (91822, 2), (91823, 2)])

/-- Fully split scalar CSR row 148974, above 1186519. -/
theorem row_148974 : ordinaryPi (FullData.A.row (148974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186519) := ⟨Elkies28.K28Z044.datum407.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148974 : Fin 149155) 1186519
    Elkies28.K28Z044.datum407.translatedRoot Elkies28.K28Z044.datum408.translatedRoot Elkies28.K28Z044.datum409.translatedRoot
    Elkies28.K28Z044.datum407.exponent Elkies28.K28Z044.datum408.exponent Elkies28.K28Z044.datum409.exponent
    Elkies28.K28Z044.datum407.root Elkies28.K28Z044.datum408.root Elkies28.K28Z044.datum409.root
    91824 91825 91826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum407 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum407 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum407 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum408 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum408 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum408 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum409 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum409 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum409 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148974) =
      [(91824, 2), (91825, 2), (91826, 2)])

/-- Fully split scalar CSR row 148975, above 1186621. -/
theorem row_148975 : ordinaryPi (FullData.A.row (148975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186621) := ⟨Elkies28.K28Z044.datum412.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148975 : Fin 149155) 1186621
    Elkies28.K28Z044.datum412.translatedRoot Elkies28.K28Z044.datum413.translatedRoot Elkies28.K28Z044.datum414.translatedRoot
    Elkies28.K28Z044.datum412.exponent Elkies28.K28Z044.datum413.exponent Elkies28.K28Z044.datum414.exponent
    Elkies28.K28Z044.datum412.root Elkies28.K28Z044.datum413.root Elkies28.K28Z044.datum414.root
    91829 91830 91831
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum412 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum412 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum412 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum413 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum413 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum413 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum414 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum414 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum414 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum414 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum414 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91831, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148975) =
      [(91829, 2), (91830, 2), (91831, 2)])

/-- Fully split scalar CSR row 148976, above 1186751. -/
theorem row_148976 : ordinaryPi (FullData.A.row (148976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186751) := ⟨Elkies28.K28Z044.datum420.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148976 : Fin 149155) 1186751
    Elkies28.K28Z044.datum420.translatedRoot Elkies28.K28Z044.datum421.translatedRoot Elkies28.K28Z044.datum422.translatedRoot
    Elkies28.K28Z044.datum420.exponent Elkies28.K28Z044.datum421.exponent Elkies28.K28Z044.datum422.exponent
    Elkies28.K28Z044.datum420.root Elkies28.K28Z044.datum421.root Elkies28.K28Z044.datum422.root
    91837 91838 91839
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum420 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum420 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum420 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum421 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum421 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum421 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum422 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum422 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum422 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91839, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148976) =
      [(91837, 2), (91838, 2), (91839, 2)])

/-- Fully split scalar CSR row 148977, above 1186769. -/
theorem row_148977 : ordinaryPi (FullData.A.row (148977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186769) := ⟨Elkies28.K28Z044.datum423.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148977 : Fin 149155) 1186769
    Elkies28.K28Z044.datum423.translatedRoot Elkies28.K28Z044.datum424.translatedRoot Elkies28.K28Z044.datum425.translatedRoot
    Elkies28.K28Z044.datum423.exponent Elkies28.K28Z044.datum424.exponent Elkies28.K28Z044.datum425.exponent
    Elkies28.K28Z044.datum423.root Elkies28.K28Z044.datum424.root Elkies28.K28Z044.datum425.root
    91840 91841 91842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum423 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum423 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum423 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum424 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum424 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum424 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum425 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum425 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum425 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148977) =
      [(91840, 2), (91841, 2), (91842, 2)])

/-- Fully split scalar CSR row 148978, above 1186811. -/
theorem row_148978 : ordinaryPi (FullData.A.row (148978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186811) := ⟨Elkies28.K28Z044.datum428.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148978 : Fin 149155) 1186811
    Elkies28.K28Z044.datum428.translatedRoot Elkies28.K28Z044.datum429.translatedRoot Elkies28.K28Z044.datum430.translatedRoot
    Elkies28.K28Z044.datum428.exponent Elkies28.K28Z044.datum429.exponent Elkies28.K28Z044.datum430.exponent
    Elkies28.K28Z044.datum428.root Elkies28.K28Z044.datum429.root Elkies28.K28Z044.datum430.root
    91845 91846 91847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum428 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum428 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum428 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum429 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum429 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum429 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum430 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum430 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum430 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148978) =
      [(91845, 2), (91846, 2), (91847, 2)])

/-- Fully split scalar CSR row 148979, above 1186813. -/
theorem row_148979 : ordinaryPi (FullData.A.row (148979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186813) := ⟨Elkies28.K28Z044.datum431.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148979 : Fin 149155) 1186813
    Elkies28.K28Z044.datum431.translatedRoot Elkies28.K28Z044.datum432.translatedRoot Elkies28.K28Z044.datum433.translatedRoot
    Elkies28.K28Z044.datum431.exponent Elkies28.K28Z044.datum432.exponent Elkies28.K28Z044.datum433.exponent
    Elkies28.K28Z044.datum431.root Elkies28.K28Z044.datum432.root Elkies28.K28Z044.datum433.root
    91848 91849 91850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum431 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum431 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum431 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum432 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum432 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum432 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum433 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum433 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum433 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148979) =
      [(91848, 2), (91849, 2), (91850, 2)])

/-- Fully split scalar CSR row 148980, above 1186931. -/
theorem row_148980 : ordinaryPi (FullData.A.row (148980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186931) := ⟨Elkies28.K28Z044.datum437.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148980 : Fin 149155) 1186931
    Elkies28.K28Z044.datum437.translatedRoot Elkies28.K28Z044.datum438.translatedRoot Elkies28.K28Z044.datum439.translatedRoot
    Elkies28.K28Z044.datum437.exponent Elkies28.K28Z044.datum438.exponent Elkies28.K28Z044.datum439.exponent
    Elkies28.K28Z044.datum437.root Elkies28.K28Z044.datum438.root Elkies28.K28Z044.datum439.root
    91854 91855 91856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum437 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum437 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum437 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum438 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum438 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum438 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum439 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum439 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum439 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148980) =
      [(91854, 2), (91855, 2), (91856, 2)])

/-- Fully split scalar CSR row 148981, above 1186937. -/
theorem row_148981 : ordinaryPi (FullData.A.row (148981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1186937) := ⟨Elkies28.K28Z044.datum440.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148981 : Fin 149155) 1186937
    Elkies28.K28Z044.datum440.translatedRoot Elkies28.K28Z044.datum441.translatedRoot Elkies28.K28Z044.datum442.translatedRoot
    Elkies28.K28Z044.datum440.exponent Elkies28.K28Z044.datum441.exponent Elkies28.K28Z044.datum442.exponent
    Elkies28.K28Z044.datum440.root Elkies28.K28Z044.datum441.root Elkies28.K28Z044.datum442.root
    91857 91858 91859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum440 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum440 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum440 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum441 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum441 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum441 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum442 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum442 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum442 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148981) =
      [(91857, 2), (91858, 2), (91859, 2)])

/-- Fully split scalar CSR row 148982, above 1187047. -/
theorem row_148982 : ordinaryPi (FullData.A.row (148982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1187047) := ⟨Elkies28.K28Z044.datum447.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148982 : Fin 149155) 1187047
    Elkies28.K28Z044.datum447.translatedRoot Elkies28.K28Z044.datum448.translatedRoot Elkies28.K28Z044.datum449.translatedRoot
    Elkies28.K28Z044.datum447.exponent Elkies28.K28Z044.datum448.exponent Elkies28.K28Z044.datum449.exponent
    Elkies28.K28Z044.datum447.root Elkies28.K28Z044.datum448.root Elkies28.K28Z044.datum449.root
    91864 91865 91866
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum447 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum447 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum447 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum447 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum447 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum448 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum448 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum448 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum448 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum448 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum449 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum449 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum449 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91866, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148982) =
      [(91864, 2), (91865, 2), (91866, 2)])

/-- Fully split scalar CSR row 148983, above 1187051. -/
theorem row_148983 : ordinaryPi (FullData.A.row (148983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1187051) := ⟨Elkies28.K28Z044.datum450.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148983 : Fin 149155) 1187051
    Elkies28.K28Z044.datum450.translatedRoot Elkies28.K28Z044.datum451.translatedRoot Elkies28.K28Z044.datum452.translatedRoot
    Elkies28.K28Z044.datum450.exponent Elkies28.K28Z044.datum451.exponent Elkies28.K28Z044.datum452.exponent
    Elkies28.K28Z044.datum450.root Elkies28.K28Z044.datum451.root Elkies28.K28Z044.datum452.root
    91867 91868 91869
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum450 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum450 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum450 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum451 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum451 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum451 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum452 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum452 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum452 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91869, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148983) =
      [(91867, 2), (91868, 2), (91869, 2)])

/-- Fully split scalar CSR row 148984, above 1187141. -/
theorem row_148984 : ordinaryPi (FullData.A.row (148984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1187141) := ⟨Elkies28.K28Z044.datum456.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148984 : Fin 149155) 1187141
    Elkies28.K28Z044.datum456.translatedRoot Elkies28.K28Z044.datum457.translatedRoot Elkies28.K28Z044.datum458.translatedRoot
    Elkies28.K28Z044.datum456.exponent Elkies28.K28Z044.datum457.exponent Elkies28.K28Z044.datum458.exponent
    Elkies28.K28Z044.datum456.root Elkies28.K28Z044.datum457.root Elkies28.K28Z044.datum458.root
    91873 91874 91875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum456 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum456 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum456 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum457 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum457 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum457 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum458 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum458 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum458 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148984) =
      [(91873, 2), (91874, 2), (91875, 2)])

/-- Fully split scalar CSR row 148985, above 1187233. -/
theorem row_148985 : ordinaryPi (FullData.A.row (148985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1187233) := ⟨Elkies28.K28Z044.datum463.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148985 : Fin 149155) 1187233
    Elkies28.K28Z044.datum463.translatedRoot Elkies28.K28Z044.datum464.translatedRoot Elkies28.K28Z044.datum465.translatedRoot
    Elkies28.K28Z044.datum463.exponent Elkies28.K28Z044.datum464.exponent Elkies28.K28Z044.datum465.exponent
    Elkies28.K28Z044.datum463.root Elkies28.K28Z044.datum464.root Elkies28.K28Z044.datum465.root
    91880 91881 91882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum463 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum463 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum463 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum464 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum464 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum464 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum465 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum465 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum465 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148985) =
      [(91880, 2), (91881, 2), (91882, 2)])

/-- Fully split scalar CSR row 148986, above 1187357. -/
theorem row_148986 : ordinaryPi (FullData.A.row (148986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1187357) := ⟨Elkies28.K28Z044.datum473.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148986 : Fin 149155) 1187357
    Elkies28.K28Z044.datum473.translatedRoot Elkies28.K28Z044.datum474.translatedRoot Elkies28.K28Z044.datum475.translatedRoot
    Elkies28.K28Z044.datum473.exponent Elkies28.K28Z044.datum474.exponent Elkies28.K28Z044.datum475.exponent
    Elkies28.K28Z044.datum473.root Elkies28.K28Z044.datum474.root Elkies28.K28Z044.datum475.root
    91890 91891 91892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum473 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum473 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum473 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum474 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum474 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum474 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum475 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum475 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum475 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148986) =
      [(91890, 2), (91891, 2), (91892, 2)])

/-- Fully split scalar CSR row 148987, above 1187387. -/
theorem row_148987 : ordinaryPi (FullData.A.row (148987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1187387) := ⟨Elkies28.K28Z044.datum479.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148987 : Fin 149155) 1187387
    Elkies28.K28Z044.datum479.translatedRoot Elkies28.K28Z044.datum480.translatedRoot Elkies28.K28Z044.datum481.translatedRoot
    Elkies28.K28Z044.datum479.exponent Elkies28.K28Z044.datum480.exponent Elkies28.K28Z044.datum481.exponent
    Elkies28.K28Z044.datum479.root Elkies28.K28Z044.datum480.root Elkies28.K28Z044.datum481.root
    91896 91897 91898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum479 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum479 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum479 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum480 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum480 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum480 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum481 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum481 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum481 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148987) =
      [(91896, 2), (91897, 2), (91898, 2)])

/-- Fully split scalar CSR row 148988, above 1187629. -/
theorem row_148988 : ordinaryPi (FullData.A.row (148988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1187629) := ⟨Elkies28.K28Z044.datum491.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148988 : Fin 149155) 1187629
    Elkies28.K28Z044.datum491.translatedRoot Elkies28.K28Z044.datum492.translatedRoot Elkies28.K28Z044.datum493.translatedRoot
    Elkies28.K28Z044.datum491.exponent Elkies28.K28Z044.datum492.exponent Elkies28.K28Z044.datum493.exponent
    Elkies28.K28Z044.datum491.root Elkies28.K28Z044.datum492.root Elkies28.K28Z044.datum493.root
    91908 91909 91910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum491 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum491 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum491 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum492 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum492 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum492 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum493 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum493 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum493 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148988) =
      [(91908, 2), (91909, 2), (91910, 2)])

/-- Fully split scalar CSR row 148989, above 1187873. -/
theorem row_148989 : ordinaryPi (FullData.A.row (148989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1187873) := ⟨Elkies28.K28Z044.datum507.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148989 : Fin 149155) 1187873
    Elkies28.K28Z044.datum507.translatedRoot Elkies28.K28Z044.datum508.translatedRoot Elkies28.K28Z044.datum509.translatedRoot
    Elkies28.K28Z044.datum507.exponent Elkies28.K28Z044.datum508.exponent Elkies28.K28Z044.datum509.exponent
    Elkies28.K28Z044.datum507.root Elkies28.K28Z044.datum508.root Elkies28.K28Z044.datum509.root
    91924 91925 91926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum507 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum507 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum507 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum508 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum508 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum508 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum509 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum509 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum509 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148989) =
      [(91924, 2), (91925, 2), (91926, 2)])

/-- Fully split scalar CSR row 148990, above 1187941. -/
theorem row_148990 : ordinaryPi (FullData.A.row (148990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1187941) := ⟨Elkies28.K28Z044.datum512.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148990 : Fin 149155) 1187941
    Elkies28.K28Z044.datum512.translatedRoot Elkies28.K28Z044.datum513.translatedRoot Elkies28.K28Z044.datum514.translatedRoot
    Elkies28.K28Z044.datum512.exponent Elkies28.K28Z044.datum513.exponent Elkies28.K28Z044.datum514.exponent
    Elkies28.K28Z044.datum512.root Elkies28.K28Z044.datum513.root Elkies28.K28Z044.datum514.root
    91929 91930 91931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum512 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum512 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum512 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum513 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum513 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum513 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum514 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum514 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum514 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148990) =
      [(91929, 2), (91930, 2), (91931, 2)])

/-- Fully split scalar CSR row 148991, above 1188041. -/
theorem row_148991 : ordinaryPi (FullData.A.row (148991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1188041) := ⟨Elkies28.K28Z044.datum521.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148991 : Fin 149155) 1188041
    Elkies28.K28Z044.datum521.translatedRoot Elkies28.K28Z044.datum522.translatedRoot Elkies28.K28Z044.datum523.translatedRoot
    Elkies28.K28Z044.datum521.exponent Elkies28.K28Z044.datum522.exponent Elkies28.K28Z044.datum523.exponent
    Elkies28.K28Z044.datum521.root Elkies28.K28Z044.datum522.root Elkies28.K28Z044.datum523.root
    91938 91939 91940
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum521 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum521 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum521 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum522 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum522 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum522 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum523 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum523 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum523 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91940, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148991) =
      [(91938, 2), (91939, 2), (91940, 2)])

/-- Fully split scalar CSR row 148992, above 1188263. -/
theorem row_148992 : ordinaryPi (FullData.A.row (148992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1188263) := ⟨Elkies28.K28Z044.datum533.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148992 : Fin 149155) 1188263
    Elkies28.K28Z044.datum533.translatedRoot Elkies28.K28Z044.datum534.translatedRoot Elkies28.K28Z044.datum535.translatedRoot
    Elkies28.K28Z044.datum533.exponent Elkies28.K28Z044.datum534.exponent Elkies28.K28Z044.datum535.exponent
    Elkies28.K28Z044.datum533.root Elkies28.K28Z044.datum534.root Elkies28.K28Z044.datum535.root
    91950 91951 91952
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum533 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum533 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum533 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum534 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum534 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum534 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum535 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum535 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum535 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91952, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148992) =
      [(91950, 2), (91951, 2), (91952, 2)])

/-- Fully split scalar CSR row 148993, above 1188359. -/
theorem row_148993 : ordinaryPi (FullData.A.row (148993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1188359) := ⟨Elkies28.K28Z044.datum540.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148993 : Fin 149155) 1188359
    Elkies28.K28Z044.datum540.translatedRoot Elkies28.K28Z044.datum541.translatedRoot Elkies28.K28Z044.datum542.translatedRoot
    Elkies28.K28Z044.datum540.exponent Elkies28.K28Z044.datum541.exponent Elkies28.K28Z044.datum542.exponent
    Elkies28.K28Z044.datum540.root Elkies28.K28Z044.datum541.root Elkies28.K28Z044.datum542.root
    91957 91958 91959
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum540 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum540 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum540 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum540 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum540 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum541 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum541 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum541 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum542 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum542 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum542 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91959, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148993) =
      [(91957, 2), (91958, 2), (91959, 2)])

/-- Fully split scalar CSR row 148994, above 1188377. -/
theorem row_148994 : ordinaryPi (FullData.A.row (148994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1188377) := ⟨Elkies28.K28Z044.datum544.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148994 : Fin 149155) 1188377
    Elkies28.K28Z044.datum544.translatedRoot Elkies28.K28Z044.datum545.translatedRoot Elkies28.K28Z044.datum546.translatedRoot
    Elkies28.K28Z044.datum544.exponent Elkies28.K28Z044.datum545.exponent Elkies28.K28Z044.datum546.exponent
    Elkies28.K28Z044.datum544.root Elkies28.K28Z044.datum545.root Elkies28.K28Z044.datum546.root
    91961 91962 91963
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum544 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum544 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum544 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum545 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum545 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum545 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum546 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum546 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum546 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91963, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148994) =
      [(91961, 2), (91962, 2), (91963, 2)])

/-- Fully split scalar CSR row 148995, above 1188457. -/
theorem row_148995 : ordinaryPi (FullData.A.row (148995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1188457) := ⟨Elkies28.K28Z044.datum548.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148995 : Fin 149155) 1188457
    Elkies28.K28Z044.datum548.translatedRoot Elkies28.K28Z044.datum549.translatedRoot Elkies28.K28Z044.datum550.translatedRoot
    Elkies28.K28Z044.datum548.exponent Elkies28.K28Z044.datum549.exponent Elkies28.K28Z044.datum550.exponent
    Elkies28.K28Z044.datum548.root Elkies28.K28Z044.datum549.root Elkies28.K28Z044.datum550.root
    91965 91966 91967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum548 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum548 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum548 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum549 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum549 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum549 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum550 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum550 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum550 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148995) =
      [(91965, 2), (91966, 2), (91967, 2)])

/-- Fully split scalar CSR row 148996, above 1188679. -/
theorem row_148996 : ordinaryPi (FullData.A.row (148996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1188679) := ⟨Elkies28.K28Z044.datum561.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148996 : Fin 149155) 1188679
    Elkies28.K28Z044.datum561.translatedRoot Elkies28.K28Z044.datum562.translatedRoot Elkies28.K28Z044.datum563.translatedRoot
    Elkies28.K28Z044.datum561.exponent Elkies28.K28Z044.datum562.exponent Elkies28.K28Z044.datum563.exponent
    Elkies28.K28Z044.datum561.root Elkies28.K28Z044.datum562.root Elkies28.K28Z044.datum563.root
    91978 91979 91980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum561 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum561 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum561 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum562 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum562 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum562 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum563 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum563 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum563 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148996) =
      [(91978, 2), (91979, 2), (91980, 2)])

/-- Fully split scalar CSR row 148997, above 1188689. -/
theorem row_148997 : ordinaryPi (FullData.A.row (148997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1188689) := ⟨Elkies28.K28Z044.datum564.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148997 : Fin 149155) 1188689
    Elkies28.K28Z044.datum564.translatedRoot Elkies28.K28Z044.datum565.translatedRoot Elkies28.K28Z044.datum566.translatedRoot
    Elkies28.K28Z044.datum564.exponent Elkies28.K28Z044.datum565.exponent Elkies28.K28Z044.datum566.exponent
    Elkies28.K28Z044.datum564.root Elkies28.K28Z044.datum565.root Elkies28.K28Z044.datum566.root
    91981 91982 91983
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum564 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum564 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum564 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum565 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum565 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum565 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum566 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum566 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum566 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91983, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148997) =
      [(91981, 2), (91982, 2), (91983, 2)])

/-- Fully split scalar CSR row 148998, above 1188977. -/
theorem row_148998 : ordinaryPi (FullData.A.row (148998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1188977) := ⟨Elkies28.K28Z044.datum573.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148998 : Fin 149155) 1188977
    Elkies28.K28Z044.datum573.translatedRoot Elkies28.K28Z044.datum574.translatedRoot Elkies28.K28Z044.datum575.translatedRoot
    Elkies28.K28Z044.datum573.exponent Elkies28.K28Z044.datum574.exponent Elkies28.K28Z044.datum575.exponent
    Elkies28.K28Z044.datum573.root Elkies28.K28Z044.datum574.root Elkies28.K28Z044.datum575.root
    91990 91991 91992
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum573 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum573 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum573 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum574 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum574 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum574 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum575 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum575 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum575 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91992, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148998) =
      [(91990, 2), (91991, 2), (91992, 2)])

/-- Fully split scalar CSR row 148999, above 1189021. -/
theorem row_148999 : ordinaryPi (FullData.A.row (148999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1189021) := ⟨Elkies28.K28Z044.datum579.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148999 : Fin 149155) 1189021
    Elkies28.K28Z044.datum579.translatedRoot Elkies28.K28Z044.datum580.translatedRoot Elkies28.K28Z044.datum581.translatedRoot
    Elkies28.K28Z044.datum579.exponent Elkies28.K28Z044.datum580.exponent Elkies28.K28Z044.datum581.exponent
    Elkies28.K28Z044.datum579.root Elkies28.K28Z044.datum580.root Elkies28.K28Z044.datum581.root
    91996 91997 91998
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum579 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum579 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum579 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91996, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum580 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum580 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum580 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum581 ∈ Elkies28.K28C459.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum581 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum581 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91998, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148999) =
      [(91996, 2), (91997, 2), (91998, 2)])

/-- Fully split scalar CSR row 149000, above 1189057. -/
theorem row_149000 : ordinaryPi (FullData.A.row (149000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1189057) := ⟨Elkies28.K28Z044.datum583.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149000 : Fin 149155) 1189057
    Elkies28.K28Z044.datum583.translatedRoot Elkies28.K28Z044.datum584.translatedRoot Elkies28.K28Z044.datum585.translatedRoot
    Elkies28.K28Z044.datum583.exponent Elkies28.K28Z044.datum584.exponent Elkies28.K28Z044.datum585.exponent
    Elkies28.K28Z044.datum583.root Elkies28.K28Z044.datum584.root Elkies28.K28Z044.datum585.root
    92000 92001 92002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum583 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum583 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum583 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum584 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum584 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum584 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum585 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum585 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum585 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149000) =
      [(92000, 2), (92001, 2), (92002, 2)])

/-- Fully split scalar CSR row 149001, above 1189163. -/
theorem row_149001 : ordinaryPi (FullData.A.row (149001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1189163) := ⟨Elkies28.K28Z044.datum591.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149001 : Fin 149155) 1189163
    Elkies28.K28Z044.datum591.translatedRoot Elkies28.K28Z044.datum592.translatedRoot Elkies28.K28Z044.datum593.translatedRoot
    Elkies28.K28Z044.datum591.exponent Elkies28.K28Z044.datum592.exponent Elkies28.K28Z044.datum593.exponent
    Elkies28.K28Z044.datum591.root Elkies28.K28Z044.datum592.root Elkies28.K28Z044.datum593.root
    92008 92009 92010
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum591 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum591 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum591 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum592 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum592 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum592 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum593 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum593 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum593 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92010, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149001) =
      [(92008, 2), (92009, 2), (92010, 2)])

/-- Fully split scalar CSR row 149002, above 1189193. -/
theorem row_149002 : ordinaryPi (FullData.A.row (149002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1189193) := ⟨Elkies28.K28Z044.datum595.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149002 : Fin 149155) 1189193
    Elkies28.K28Z044.datum595.translatedRoot Elkies28.K28Z044.datum596.translatedRoot Elkies28.K28Z044.datum597.translatedRoot
    Elkies28.K28Z044.datum595.exponent Elkies28.K28Z044.datum596.exponent Elkies28.K28Z044.datum597.exponent
    Elkies28.K28Z044.datum595.root Elkies28.K28Z044.datum596.root Elkies28.K28Z044.datum597.root
    92012 92013 92014
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum595 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum595 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum595 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum596 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum596 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum596 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum597 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum597 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum597 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92014, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149002) =
      [(92012, 2), (92013, 2), (92014, 2)])

/-- Fully split scalar CSR row 149003, above 1189339. -/
theorem row_149003 : ordinaryPi (FullData.A.row (149003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1189339) := ⟨Elkies28.K28Z044.datum603.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149003 : Fin 149155) 1189339
    Elkies28.K28Z044.datum603.translatedRoot Elkies28.K28Z044.datum604.translatedRoot Elkies28.K28Z044.datum605.translatedRoot
    Elkies28.K28Z044.datum603.exponent Elkies28.K28Z044.datum604.exponent Elkies28.K28Z044.datum605.exponent
    Elkies28.K28Z044.datum603.root Elkies28.K28Z044.datum604.root Elkies28.K28Z044.datum605.root
    92020 92021 92022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum603 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum603 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum603 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum604 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum604 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum604 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum605 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum605 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum605 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149003) =
      [(92020, 2), (92021, 2), (92022, 2)])

/-- Fully split scalar CSR row 149004, above 1189387. -/
theorem row_149004 : ordinaryPi (FullData.A.row (149004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1189387) := ⟨Elkies28.K28Z044.datum606.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149004 : Fin 149155) 1189387
    Elkies28.K28Z044.datum606.translatedRoot Elkies28.K28Z044.datum607.translatedRoot Elkies28.K28Z044.datum608.translatedRoot
    Elkies28.K28Z044.datum606.exponent Elkies28.K28Z044.datum607.exponent Elkies28.K28Z044.datum608.exponent
    Elkies28.K28Z044.datum606.root Elkies28.K28Z044.datum607.root Elkies28.K28Z044.datum608.root
    92023 92024 92025
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum606 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum606 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum606 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum607 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum607 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum607 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum608 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum608 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum608 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92025, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149004) =
      [(92023, 2), (92024, 2), (92025, 2)])

/-- Fully split scalar CSR row 149005, above 1189633. -/
theorem row_149005 : ordinaryPi (FullData.A.row (149005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1189633) := ⟨Elkies28.K28Z044.datum620.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149005 : Fin 149155) 1189633
    Elkies28.K28Z044.datum620.translatedRoot Elkies28.K28Z044.datum621.translatedRoot Elkies28.K28Z044.datum622.translatedRoot
    Elkies28.K28Z044.datum620.exponent Elkies28.K28Z044.datum621.exponent Elkies28.K28Z044.datum622.exponent
    Elkies28.K28Z044.datum620.root Elkies28.K28Z044.datum621.root Elkies28.K28Z044.datum622.root
    92037 92038 92039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum620 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum620 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum620 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum621 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum621 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum621 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum622 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum622 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum622 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149005) =
      [(92037, 2), (92038, 2), (92039, 2)])

/-- Fully split scalar CSR row 149006, above 1189703. -/
theorem row_149006 : ordinaryPi (FullData.A.row (149006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1189703) := ⟨Elkies28.K28Z044.datum625.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149006 : Fin 149155) 1189703
    Elkies28.K28Z044.datum625.translatedRoot Elkies28.K28Z044.datum626.translatedRoot Elkies28.K28Z044.datum627.translatedRoot
    Elkies28.K28Z044.datum625.exponent Elkies28.K28Z044.datum626.exponent Elkies28.K28Z044.datum627.exponent
    Elkies28.K28Z044.datum625.root Elkies28.K28Z044.datum626.root Elkies28.K28Z044.datum627.root
    92042 92043 92044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum625 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum625 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum625 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum626 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum626 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum626 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum627 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum627 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum627 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149006) =
      [(92042, 2), (92043, 2), (92044, 2)])

/-- Fully split scalar CSR row 149007, above 1189763. -/
theorem row_149007 : ordinaryPi (FullData.A.row (149007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1189763) := ⟨Elkies28.K28Z044.datum631.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149007 : Fin 149155) 1189763
    Elkies28.K28Z044.datum631.translatedRoot Elkies28.K28Z044.datum632.translatedRoot Elkies28.K28Z044.datum633.translatedRoot
    Elkies28.K28Z044.datum631.exponent Elkies28.K28Z044.datum632.exponent Elkies28.K28Z044.datum633.exponent
    Elkies28.K28Z044.datum631.root Elkies28.K28Z044.datum632.root Elkies28.K28Z044.datum633.root
    92048 92049 92050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum631 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum631 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum631 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum632 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum632 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum632 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum633 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum633 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum633 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149007) =
      [(92048, 2), (92049, 2), (92050, 2)])

/-- Fully split scalar CSR row 149008, above 1190023. -/
theorem row_149008 : ordinaryPi (FullData.A.row (149008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1190023) := ⟨Elkies28.K28Z044.datum642.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149008 : Fin 149155) 1190023
    Elkies28.K28Z044.datum642.translatedRoot Elkies28.K28Z044.datum643.translatedRoot Elkies28.K28Z044.datum644.translatedRoot
    Elkies28.K28Z044.datum642.exponent Elkies28.K28Z044.datum643.exponent Elkies28.K28Z044.datum644.exponent
    Elkies28.K28Z044.datum642.root Elkies28.K28Z044.datum643.root Elkies28.K28Z044.datum644.root
    92059 92060 92061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum642 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum642 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum642 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum643 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum643 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum643 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum644 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum644 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum644 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149008) =
      [(92059, 2), (92060, 2), (92061, 2)])

/-- Fully split scalar CSR row 149009, above 1190201. -/
theorem row_149009 : ordinaryPi (FullData.A.row (149009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1190201) := ⟨Elkies28.K28Z044.datum653.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149009 : Fin 149155) 1190201
    Elkies28.K28Z044.datum653.translatedRoot Elkies28.K28Z044.datum654.translatedRoot Elkies28.K28Z044.datum655.translatedRoot
    Elkies28.K28Z044.datum653.exponent Elkies28.K28Z044.datum654.exponent Elkies28.K28Z044.datum655.exponent
    Elkies28.K28Z044.datum653.root Elkies28.K28Z044.datum654.root Elkies28.K28Z044.datum655.root
    92070 92071 92072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum653 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum653 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum653 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum654 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum654 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum654 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum655 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum655 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum655 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149009) =
      [(92070, 2), (92071, 2), (92072, 2)])

/-- Fully split scalar CSR row 149010, above 1190359. -/
theorem row_149010 : ordinaryPi (FullData.A.row (149010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1190359) := ⟨Elkies28.K28Z044.datum661.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149010 : Fin 149155) 1190359
    Elkies28.K28Z044.datum661.translatedRoot Elkies28.K28Z044.datum662.translatedRoot Elkies28.K28Z044.datum663.translatedRoot
    Elkies28.K28Z044.datum661.exponent Elkies28.K28Z044.datum662.exponent Elkies28.K28Z044.datum663.exponent
    Elkies28.K28Z044.datum661.root Elkies28.K28Z044.datum662.root Elkies28.K28Z044.datum663.root
    92078 92079 92080
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum661 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum661 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum661 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum662 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum662 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum662 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum663 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum663 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum663 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92080, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149010) =
      [(92078, 2), (92079, 2), (92080, 2)])

/-- Fully split scalar CSR row 149011, above 1190489. -/
theorem row_149011 : ordinaryPi (FullData.A.row (149011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1190489) := ⟨Elkies28.K28Z044.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149011 : Fin 149155) 1190489
    Elkies28.K28Z044.datum668.translatedRoot Elkies28.K28Z044.datum669.translatedRoot Elkies28.K28Z044.datum670.translatedRoot
    Elkies28.K28Z044.datum668.exponent Elkies28.K28Z044.datum669.exponent Elkies28.K28Z044.datum670.exponent
    Elkies28.K28Z044.datum668.root Elkies28.K28Z044.datum669.root Elkies28.K28Z044.datum670.root
    92085 92086 92087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum668 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum668 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum668 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum669 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum669 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum669 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum670 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum670 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum670 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149011) =
      [(92085, 2), (92086, 2), (92087, 2)])

/-- Fully split scalar CSR row 149012, above 1190671. -/
theorem row_149012 : ordinaryPi (FullData.A.row (149012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1190671) := ⟨Elkies28.K28Z044.datum680.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149012 : Fin 149155) 1190671
    Elkies28.K28Z044.datum680.translatedRoot Elkies28.K28Z044.datum681.translatedRoot Elkies28.K28Z044.datum682.translatedRoot
    Elkies28.K28Z044.datum680.exponent Elkies28.K28Z044.datum681.exponent Elkies28.K28Z044.datum682.exponent
    Elkies28.K28Z044.datum680.root Elkies28.K28Z044.datum681.root Elkies28.K28Z044.datum682.root
    92097 92098 92099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum680 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum680 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum680 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum681 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum681 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum681 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum682 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum682 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum682 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149012) =
      [(92097, 2), (92098, 2), (92099, 2)])

/-- Fully split scalar CSR row 149013, above 1190737. -/
theorem row_149013 : ordinaryPi (FullData.A.row (149013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1190737) := ⟨Elkies28.K28Z044.datum685.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149013 : Fin 149155) 1190737
    Elkies28.K28Z044.datum685.translatedRoot Elkies28.K28Z044.datum686.translatedRoot Elkies28.K28Z044.datum687.translatedRoot
    Elkies28.K28Z044.datum685.exponent Elkies28.K28Z044.datum686.exponent Elkies28.K28Z044.datum687.exponent
    Elkies28.K28Z044.datum685.root Elkies28.K28Z044.datum686.root Elkies28.K28Z044.datum687.root
    92102 92103 92104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum685 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum685 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum685 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum686 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum686 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum686 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum687 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum687 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum687 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149013) =
      [(92102, 2), (92103, 2), (92104, 2)])

/-- Fully split scalar CSR row 149014, above 1190809. -/
theorem row_149014 : ordinaryPi (FullData.A.row (149014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1190809) := ⟨Elkies28.K28Z044.datum693.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149014 : Fin 149155) 1190809
    Elkies28.K28Z044.datum693.translatedRoot Elkies28.K28Z044.datum694.translatedRoot Elkies28.K28Z044.datum695.translatedRoot
    Elkies28.K28Z044.datum693.exponent Elkies28.K28Z044.datum694.exponent Elkies28.K28Z044.datum695.exponent
    Elkies28.K28Z044.datum693.root Elkies28.K28Z044.datum694.root Elkies28.K28Z044.datum695.root
    92110 92111 92112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum693 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum693 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum693 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum694 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum694 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum694 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum695 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum695 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum695 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149014) =
      [(92110, 2), (92111, 2), (92112, 2)])

/-- Fully split scalar CSR row 149015, above 1190831. -/
theorem row_149015 : ordinaryPi (FullData.A.row (149015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1190831) := ⟨Elkies28.K28Z044.datum696.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149015 : Fin 149155) 1190831
    Elkies28.K28Z044.datum696.translatedRoot Elkies28.K28Z044.datum697.translatedRoot Elkies28.K28Z044.datum698.translatedRoot
    Elkies28.K28Z044.datum696.exponent Elkies28.K28Z044.datum697.exponent Elkies28.K28Z044.datum698.exponent
    Elkies28.K28Z044.datum696.root Elkies28.K28Z044.datum697.root Elkies28.K28Z044.datum698.root
    92113 92114 92115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum696 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum696 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum696 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum697 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum697 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum697 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum698 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum698 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum698 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149015) =
      [(92113, 2), (92114, 2), (92115, 2)])

/-- Fully split scalar CSR row 149016, above 1191079. -/
theorem row_149016 : ordinaryPi (FullData.A.row (149016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1191079) := ⟨Elkies28.K28Z044.datum709.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149016 : Fin 149155) 1191079
    Elkies28.K28Z044.datum709.translatedRoot Elkies28.K28Z044.datum710.translatedRoot Elkies28.K28Z044.datum711.translatedRoot
    Elkies28.K28Z044.datum709.exponent Elkies28.K28Z044.datum710.exponent Elkies28.K28Z044.datum711.exponent
    Elkies28.K28Z044.datum709.root Elkies28.K28Z044.datum710.root Elkies28.K28Z044.datum711.root
    92126 92127 92128
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum709 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum709 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum709 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum710 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum710 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum710 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum711 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum711 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum711 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92128, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149016) =
      [(92126, 2), (92127, 2), (92128, 2)])

/-- Fully split scalar CSR row 149017, above 1191097. -/
theorem row_149017 : ordinaryPi (FullData.A.row (149017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1191097) := ⟨Elkies28.K28Z044.datum713.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149017 : Fin 149155) 1191097
    Elkies28.K28Z044.datum713.translatedRoot Elkies28.K28Z044.datum714.translatedRoot Elkies28.K28Z044.datum715.translatedRoot
    Elkies28.K28Z044.datum713.exponent Elkies28.K28Z044.datum714.exponent Elkies28.K28Z044.datum715.exponent
    Elkies28.K28Z044.datum713.root Elkies28.K28Z044.datum714.root Elkies28.K28Z044.datum715.root
    92130 92131 92132
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum713 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum713 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum713 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum714 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum714 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum714 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum715 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum715 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum715 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92132, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149017) =
      [(92130, 2), (92131, 2), (92132, 2)])

/-- Fully split scalar CSR row 149018, above 1191119. -/
theorem row_149018 : ordinaryPi (FullData.A.row (149018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1191119) := ⟨Elkies28.K28Z044.datum718.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149018 : Fin 149155) 1191119
    Elkies28.K28Z044.datum718.translatedRoot Elkies28.K28Z044.datum719.translatedRoot Elkies28.K28Z044.datum720.translatedRoot
    Elkies28.K28Z044.datum718.exponent Elkies28.K28Z044.datum719.exponent Elkies28.K28Z044.datum720.exponent
    Elkies28.K28Z044.datum718.root Elkies28.K28Z044.datum719.root Elkies28.K28Z044.datum720.root
    92135 92136 92137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum718 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum718 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum718 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum719 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum719 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum719 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum720 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum720 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum720 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149018) =
      [(92135, 2), (92136, 2), (92137, 2)])

/-- Fully split scalar CSR row 149019, above 1191149. -/
theorem row_149019 : ordinaryPi (FullData.A.row (149019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1191149) := ⟨Elkies28.K28Z044.datum722.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149019 : Fin 149155) 1191149
    Elkies28.K28Z044.datum722.translatedRoot Elkies28.K28Z044.datum723.translatedRoot Elkies28.K28Z044.datum724.translatedRoot
    Elkies28.K28Z044.datum722.exponent Elkies28.K28Z044.datum723.exponent Elkies28.K28Z044.datum724.exponent
    Elkies28.K28Z044.datum722.root Elkies28.K28Z044.datum723.root Elkies28.K28Z044.datum724.root
    92139 92140 92141
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum722 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum722 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum722 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum723 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum723 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum723 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum724 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum724 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum724 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92141, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149019) =
      [(92139, 2), (92140, 2), (92141, 2)])

/-- Fully split scalar CSR row 149020, above 1191353. -/
theorem row_149020 : ordinaryPi (FullData.A.row (149020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1191353) := ⟨Elkies28.K28Z044.datum730.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149020 : Fin 149155) 1191353
    Elkies28.K28Z044.datum730.translatedRoot Elkies28.K28Z044.datum731.translatedRoot Elkies28.K28Z044.datum732.translatedRoot
    Elkies28.K28Z044.datum730.exponent Elkies28.K28Z044.datum731.exponent Elkies28.K28Z044.datum732.exponent
    Elkies28.K28Z044.datum730.root Elkies28.K28Z044.datum731.root Elkies28.K28Z044.datum732.root
    92147 92148 92149
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum730 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum730 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum730 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum731 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum731 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum731 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum732 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum732 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum732 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92149, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149020) =
      [(92147, 2), (92148, 2), (92149, 2)])

/-- Fully split scalar CSR row 149021, above 1191559. -/
theorem row_149021 : ordinaryPi (FullData.A.row (149021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1191559) := ⟨Elkies28.K28Z044.datum739.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149021 : Fin 149155) 1191559
    Elkies28.K28Z044.datum739.translatedRoot Elkies28.K28Z044.datum740.translatedRoot Elkies28.K28Z044.datum741.translatedRoot
    Elkies28.K28Z044.datum739.exponent Elkies28.K28Z044.datum740.exponent Elkies28.K28Z044.datum741.exponent
    Elkies28.K28Z044.datum739.root Elkies28.K28Z044.datum740.root Elkies28.K28Z044.datum741.root
    92156 92157 92158
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum739 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum739 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum739 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum739 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum739 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum740 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum740 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum740 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum741 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum741 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum741 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92158, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149021) =
      [(92156, 2), (92157, 2), (92158, 2)])

/-- Fully split scalar CSR row 149022, above 1191577. -/
theorem row_149022 : ordinaryPi (FullData.A.row (149022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1191577) := ⟨Elkies28.K28Z044.datum743.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149022 : Fin 149155) 1191577
    Elkies28.K28Z044.datum743.translatedRoot Elkies28.K28Z044.datum744.translatedRoot Elkies28.K28Z044.datum745.translatedRoot
    Elkies28.K28Z044.datum743.exponent Elkies28.K28Z044.datum744.exponent Elkies28.K28Z044.datum745.exponent
    Elkies28.K28Z044.datum743.root Elkies28.K28Z044.datum744.root Elkies28.K28Z044.datum745.root
    92160 92161 92162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum743 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum743 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum743 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum744 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum744 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum744 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum745 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum745 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum745 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149022) =
      [(92160, 2), (92161, 2), (92162, 2)])

/-- Fully split scalar CSR row 149023, above 1191601. -/
theorem row_149023 : ordinaryPi (FullData.A.row (149023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1191601) := ⟨Elkies28.K28Z044.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149023 : Fin 149155) 1191601
    Elkies28.K28Z044.datum746.translatedRoot Elkies28.K28Z044.datum747.translatedRoot Elkies28.K28Z044.datum748.translatedRoot
    Elkies28.K28Z044.datum746.exponent Elkies28.K28Z044.datum747.exponent Elkies28.K28Z044.datum748.exponent
    Elkies28.K28Z044.datum746.root Elkies28.K28Z044.datum747.root Elkies28.K28Z044.datum748.root
    92163 92164 92165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum746 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum746 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum746 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum747 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum747 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum747 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum748 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum748 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum748 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149023) =
      [(92163, 2), (92164, 2), (92165, 2)])

/-- Fully split scalar CSR row 149024, above 1191719. -/
theorem row_149024 : ordinaryPi (FullData.A.row (149024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1191719) := ⟨Elkies28.K28Z044.datum753.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149024 : Fin 149155) 1191719
    Elkies28.K28Z044.datum753.translatedRoot Elkies28.K28Z044.datum754.translatedRoot Elkies28.K28Z044.datum755.translatedRoot
    Elkies28.K28Z044.datum753.exponent Elkies28.K28Z044.datum754.exponent Elkies28.K28Z044.datum755.exponent
    Elkies28.K28Z044.datum753.root Elkies28.K28Z044.datum754.root Elkies28.K28Z044.datum755.root
    92170 92171 92172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum753 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum753 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum753 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum754 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum754 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum754 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum755 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum755 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum755 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149024) =
      [(92170, 2), (92171, 2), (92172, 2)])

/-- Fully split scalar CSR row 149025, above 1191739. -/
theorem row_149025 : ordinaryPi (FullData.A.row (149025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1191739) := ⟨Elkies28.K28Z044.datum757.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149025 : Fin 149155) 1191739
    Elkies28.K28Z044.datum757.translatedRoot Elkies28.K28Z044.datum758.translatedRoot Elkies28.K28Z044.datum759.translatedRoot
    Elkies28.K28Z044.datum757.exponent Elkies28.K28Z044.datum758.exponent Elkies28.K28Z044.datum759.exponent
    Elkies28.K28Z044.datum757.root Elkies28.K28Z044.datum758.root Elkies28.K28Z044.datum759.root
    92174 92175 92176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum757 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum757 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum757 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum758 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum758 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum758 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum759 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum759 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum759 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149025) =
      [(92174, 2), (92175, 2), (92176, 2)])

/-- Fully split scalar CSR row 149026, above 1191781. -/
theorem row_149026 : ordinaryPi (FullData.A.row (149026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1191781) := ⟨Elkies28.K28Z044.datum761.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149026 : Fin 149155) 1191781
    Elkies28.K28Z044.datum761.translatedRoot Elkies28.K28Z044.datum762.translatedRoot Elkies28.K28Z044.datum763.translatedRoot
    Elkies28.K28Z044.datum761.exponent Elkies28.K28Z044.datum762.exponent Elkies28.K28Z044.datum763.exponent
    Elkies28.K28Z044.datum761.root Elkies28.K28Z044.datum762.root Elkies28.K28Z044.datum763.root
    92178 92179 92180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum761 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum761 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum761 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum762 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum762 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum762 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum763 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum763 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum763 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149026) =
      [(92178, 2), (92179, 2), (92180, 2)])

/-- Fully split scalar CSR row 149027, above 1191941. -/
theorem row_149027 : ordinaryPi (FullData.A.row (149027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1191941) := ⟨Elkies28.K28Z044.datum768.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149027 : Fin 149155) 1191941
    Elkies28.K28Z044.datum768.translatedRoot Elkies28.K28Z044.datum769.translatedRoot Elkies28.K28Z044.datum770.translatedRoot
    Elkies28.K28Z044.datum768.exponent Elkies28.K28Z044.datum769.exponent Elkies28.K28Z044.datum770.exponent
    Elkies28.K28Z044.datum768.root Elkies28.K28Z044.datum769.root Elkies28.K28Z044.datum770.root
    92185 92186 92187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum768 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum768 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum768 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum769 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum769 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum769 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum770 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum770 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum770 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149027) =
      [(92185, 2), (92186, 2), (92187, 2)])

/-- Fully split scalar CSR row 149028, above 1192099. -/
theorem row_149028 : ordinaryPi (FullData.A.row (149028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1192099) := ⟨Elkies28.K28Z044.datum775.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149028 : Fin 149155) 1192099
    Elkies28.K28Z044.datum775.translatedRoot Elkies28.K28Z044.datum776.translatedRoot Elkies28.K28Z044.datum777.translatedRoot
    Elkies28.K28Z044.datum775.exponent Elkies28.K28Z044.datum776.exponent Elkies28.K28Z044.datum777.exponent
    Elkies28.K28Z044.datum775.root Elkies28.K28Z044.datum776.root Elkies28.K28Z044.datum777.root
    92192 92193 92194
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum775 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum775 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum775 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum776 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum776 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum776 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum777 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum777 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum777 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92194, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149028) =
      [(92192, 2), (92193, 2), (92194, 2)])

/-- Fully split scalar CSR row 149029, above 1192127. -/
theorem row_149029 : ordinaryPi (FullData.A.row (149029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1192127) := ⟨Elkies28.K28Z044.datum778.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149029 : Fin 149155) 1192127
    Elkies28.K28Z044.datum778.translatedRoot Elkies28.K28Z044.datum779.translatedRoot Elkies28.K28Z044.datum780.translatedRoot
    Elkies28.K28Z044.datum778.exponent Elkies28.K28Z044.datum779.exponent Elkies28.K28Z044.datum780.exponent
    Elkies28.K28Z044.datum778.root Elkies28.K28Z044.datum779.root Elkies28.K28Z044.datum780.root
    92195 92196 92197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum778 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum778 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum778 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum779 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum779 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum779 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum780 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum780 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum780 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149029) =
      [(92195, 2), (92196, 2), (92197, 2)])

/-- Fully split scalar CSR row 149030, above 1192151. -/
theorem row_149030 : ordinaryPi (FullData.A.row (149030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1192151) := ⟨Elkies28.K28Z044.datum781.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149030 : Fin 149155) 1192151
    Elkies28.K28Z044.datum781.translatedRoot Elkies28.K28Z044.datum782.translatedRoot Elkies28.K28Z044.datum783.translatedRoot
    Elkies28.K28Z044.datum781.exponent Elkies28.K28Z044.datum782.exponent Elkies28.K28Z044.datum783.exponent
    Elkies28.K28Z044.datum781.root Elkies28.K28Z044.datum782.root Elkies28.K28Z044.datum783.root
    92198 92199 92200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum781 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum781 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum781 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum782 ∈ Elkies28.K28C460.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum782 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum782 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum783 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum783 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum783 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149030) =
      [(92198, 2), (92199, 2), (92200, 2)])

/-- Fully split scalar CSR row 149031, above 1192183. -/
theorem row_149031 : ordinaryPi (FullData.A.row (149031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1192183) := ⟨Elkies28.K28Z044.datum786.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149031 : Fin 149155) 1192183
    Elkies28.K28Z044.datum786.translatedRoot Elkies28.K28Z044.datum787.translatedRoot Elkies28.K28Z044.datum788.translatedRoot
    Elkies28.K28Z044.datum786.exponent Elkies28.K28Z044.datum787.exponent Elkies28.K28Z044.datum788.exponent
    Elkies28.K28Z044.datum786.root Elkies28.K28Z044.datum787.root Elkies28.K28Z044.datum788.root
    92203 92204 92205
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum786 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum786 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum786 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum787 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum787 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum787 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum788 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum788 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum788 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92205, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149031) =
      [(92203, 2), (92204, 2), (92205, 2)])

/-- Fully split scalar CSR row 149032, above 1192357. -/
theorem row_149032 : ordinaryPi (FullData.A.row (149032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1192357) := ⟨Elkies28.K28Z044.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149032 : Fin 149155) 1192357
    Elkies28.K28Z044.datum796.translatedRoot Elkies28.K28Z044.datum797.translatedRoot Elkies28.K28Z044.datum798.translatedRoot
    Elkies28.K28Z044.datum796.exponent Elkies28.K28Z044.datum797.exponent Elkies28.K28Z044.datum798.exponent
    Elkies28.K28Z044.datum796.root Elkies28.K28Z044.datum797.root Elkies28.K28Z044.datum798.root
    92213 92214 92215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum796 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum796 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum796 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum797 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum797 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum797 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum798 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum798 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum798 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149032) =
      [(92213, 2), (92214, 2), (92215, 2)])

/-- Fully split scalar CSR row 149033, above 1192561. -/
theorem row_149033 : ordinaryPi (FullData.A.row (149033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1192561) := ⟨Elkies28.K28Z044.datum807.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149033 : Fin 149155) 1192561
    Elkies28.K28Z044.datum807.translatedRoot Elkies28.K28Z044.datum808.translatedRoot Elkies28.K28Z044.datum809.translatedRoot
    Elkies28.K28Z044.datum807.exponent Elkies28.K28Z044.datum808.exponent Elkies28.K28Z044.datum809.exponent
    Elkies28.K28Z044.datum807.root Elkies28.K28Z044.datum808.root Elkies28.K28Z044.datum809.root
    92224 92225 92226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum807 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum807 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum807 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum808 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum808 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum808 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum809 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum809 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum809 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149033) =
      [(92224, 2), (92225, 2), (92226, 2)])

/-- Fully split scalar CSR row 149034, above 1192781. -/
theorem row_149034 : ordinaryPi (FullData.A.row (149034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1192781) := ⟨Elkies28.K28Z044.datum817.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149034 : Fin 149155) 1192781
    Elkies28.K28Z044.datum817.translatedRoot Elkies28.K28Z044.datum818.translatedRoot Elkies28.K28Z044.datum819.translatedRoot
    Elkies28.K28Z044.datum817.exponent Elkies28.K28Z044.datum818.exponent Elkies28.K28Z044.datum819.exponent
    Elkies28.K28Z044.datum817.root Elkies28.K28Z044.datum818.root Elkies28.K28Z044.datum819.root
    92234 92235 92236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum817 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum817 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum817 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum818 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum818 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum818 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum819 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum819 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum819 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149034) =
      [(92234, 2), (92235, 2), (92236, 2)])

/-- Fully split scalar CSR row 149035, above 1192889. -/
theorem row_149035 : ordinaryPi (FullData.A.row (149035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1192889) := ⟨Elkies28.K28Z044.datum826.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149035 : Fin 149155) 1192889
    Elkies28.K28Z044.datum826.translatedRoot Elkies28.K28Z044.datum827.translatedRoot Elkies28.K28Z044.datum828.translatedRoot
    Elkies28.K28Z044.datum826.exponent Elkies28.K28Z044.datum827.exponent Elkies28.K28Z044.datum828.exponent
    Elkies28.K28Z044.datum826.root Elkies28.K28Z044.datum827.root Elkies28.K28Z044.datum828.root
    92243 92244 92245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum826 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum826 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum826 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum827 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum827 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum827 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum828 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum828 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum828 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149035) =
      [(92243, 2), (92244, 2), (92245, 2)])

/-- Fully split scalar CSR row 149036, above 1193081. -/
theorem row_149036 : ordinaryPi (FullData.A.row (149036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1193081) := ⟨Elkies28.K28Z044.datum838.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149036 : Fin 149155) 1193081
    Elkies28.K28Z044.datum838.translatedRoot Elkies28.K28Z044.datum839.translatedRoot Elkies28.K28Z044.datum840.translatedRoot
    Elkies28.K28Z044.datum838.exponent Elkies28.K28Z044.datum839.exponent Elkies28.K28Z044.datum840.exponent
    Elkies28.K28Z044.datum838.root Elkies28.K28Z044.datum839.root Elkies28.K28Z044.datum840.root
    92255 92256 92257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum838 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum838 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum838 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum839 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum839 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum839 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum840 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum840 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum840 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149036) =
      [(92255, 2), (92256, 2), (92257, 2)])

/-- Fully split scalar CSR row 149037, above 1193131. -/
theorem row_149037 : ordinaryPi (FullData.A.row (149037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1193131) := ⟨Elkies28.K28Z044.datum844.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149037 : Fin 149155) 1193131
    Elkies28.K28Z044.datum844.translatedRoot Elkies28.K28Z044.datum845.translatedRoot Elkies28.K28Z044.datum846.translatedRoot
    Elkies28.K28Z044.datum844.exponent Elkies28.K28Z044.datum845.exponent Elkies28.K28Z044.datum846.exponent
    Elkies28.K28Z044.datum844.root Elkies28.K28Z044.datum845.root Elkies28.K28Z044.datum846.root
    92261 92262 92263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum844 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum844 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum844 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum845 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum845 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum845 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum846 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum846 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum846 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum846 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum846 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149037) =
      [(92261, 2), (92262, 2), (92263, 2)])

/-- Fully split scalar CSR row 149038, above 1193299. -/
theorem row_149038 : ordinaryPi (FullData.A.row (149038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1193299) := ⟨Elkies28.K28Z044.datum852.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149038 : Fin 149155) 1193299
    Elkies28.K28Z044.datum852.translatedRoot Elkies28.K28Z044.datum853.translatedRoot Elkies28.K28Z044.datum854.translatedRoot
    Elkies28.K28Z044.datum852.exponent Elkies28.K28Z044.datum853.exponent Elkies28.K28Z044.datum854.exponent
    Elkies28.K28Z044.datum852.root Elkies28.K28Z044.datum853.root Elkies28.K28Z044.datum854.root
    92269 92270 92271
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum852 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum852 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum852 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum853 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum853 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum853 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum854 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum854 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum854 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92271, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149038) =
      [(92269, 2), (92270, 2), (92271, 2)])

/-- Fully split scalar CSR row 149039, above 1193483. -/
theorem row_149039 : ordinaryPi (FullData.A.row (149039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1193483) := ⟨Elkies28.K28Z044.datum863.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149039 : Fin 149155) 1193483
    Elkies28.K28Z044.datum863.translatedRoot Elkies28.K28Z044.datum864.translatedRoot Elkies28.K28Z044.datum865.translatedRoot
    Elkies28.K28Z044.datum863.exponent Elkies28.K28Z044.datum864.exponent Elkies28.K28Z044.datum865.exponent
    Elkies28.K28Z044.datum863.root Elkies28.K28Z044.datum864.root Elkies28.K28Z044.datum865.root
    92280 92281 92282
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum863 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum863 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum863 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum864 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum864 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum864 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum865 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum865 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum865 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92282, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149039) =
      [(92280, 2), (92281, 2), (92282, 2)])

/-- Fully split scalar CSR row 149040, above 1193501. -/
theorem row_149040 : ordinaryPi (FullData.A.row (149040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1193501) := ⟨Elkies28.K28Z044.datum867.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149040 : Fin 149155) 1193501
    Elkies28.K28Z044.datum867.translatedRoot Elkies28.K28Z044.datum868.translatedRoot Elkies28.K28Z044.datum869.translatedRoot
    Elkies28.K28Z044.datum867.exponent Elkies28.K28Z044.datum868.exponent Elkies28.K28Z044.datum869.exponent
    Elkies28.K28Z044.datum867.root Elkies28.K28Z044.datum868.root Elkies28.K28Z044.datum869.root
    92284 92285 92286
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum867 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum867 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum867 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum868 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum868 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum868 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum869 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum869 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum869 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92286, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149040) =
      [(92284, 2), (92285, 2), (92286, 2)])

/-- Fully split scalar CSR row 149041, above 1193513. -/
theorem row_149041 : ordinaryPi (FullData.A.row (149041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1193513) := ⟨Elkies28.K28Z044.datum871.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149041 : Fin 149155) 1193513
    Elkies28.K28Z044.datum871.translatedRoot Elkies28.K28Z044.datum872.translatedRoot Elkies28.K28Z044.datum873.translatedRoot
    Elkies28.K28Z044.datum871.exponent Elkies28.K28Z044.datum872.exponent Elkies28.K28Z044.datum873.exponent
    Elkies28.K28Z044.datum871.root Elkies28.K28Z044.datum872.root Elkies28.K28Z044.datum873.root
    92288 92289 92290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum871 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum871 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum871 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum872 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum872 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum872 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum873 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum873 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum873 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149041) =
      [(92288, 2), (92289, 2), (92290, 2)])

/-- Fully split scalar CSR row 149042, above 1193653. -/
theorem row_149042 : ordinaryPi (FullData.A.row (149042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1193653) := ⟨Elkies28.K28Z044.datum880.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149042 : Fin 149155) 1193653
    Elkies28.K28Z044.datum880.translatedRoot Elkies28.K28Z044.datum881.translatedRoot Elkies28.K28Z044.datum882.translatedRoot
    Elkies28.K28Z044.datum880.exponent Elkies28.K28Z044.datum881.exponent Elkies28.K28Z044.datum882.exponent
    Elkies28.K28Z044.datum880.root Elkies28.K28Z044.datum881.root Elkies28.K28Z044.datum882.root
    92297 92298 92299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum880 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum880 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum880 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum881 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum881 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum881 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum882 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum882 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum882 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149042) =
      [(92297, 2), (92298, 2), (92299, 2)])

/-- Fully split scalar CSR row 149043, above 1193707. -/
theorem row_149043 : ordinaryPi (FullData.A.row (149043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1193707) := ⟨Elkies28.K28Z044.datum887.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149043 : Fin 149155) 1193707
    Elkies28.K28Z044.datum887.translatedRoot Elkies28.K28Z044.datum888.translatedRoot Elkies28.K28Z044.datum889.translatedRoot
    Elkies28.K28Z044.datum887.exponent Elkies28.K28Z044.datum888.exponent Elkies28.K28Z044.datum889.exponent
    Elkies28.K28Z044.datum887.root Elkies28.K28Z044.datum888.root Elkies28.K28Z044.datum889.root
    92304 92305 92306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum887 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum887 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum887 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum888 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum888 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum888 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum889 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum889 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum889 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149043) =
      [(92304, 2), (92305, 2), (92306, 2)])

/-- Fully split scalar CSR row 149044, above 1193737. -/
theorem row_149044 : ordinaryPi (FullData.A.row (149044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1193737) := ⟨Elkies28.K28Z044.datum892.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149044 : Fin 149155) 1193737
    Elkies28.K28Z044.datum892.translatedRoot Elkies28.K28Z044.datum893.translatedRoot Elkies28.K28Z044.datum894.translatedRoot
    Elkies28.K28Z044.datum892.exponent Elkies28.K28Z044.datum893.exponent Elkies28.K28Z044.datum894.exponent
    Elkies28.K28Z044.datum892.root Elkies28.K28Z044.datum893.root Elkies28.K28Z044.datum894.root
    92309 92310 92311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum892 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum892 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum892 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum893 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum893 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum893 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum894 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum894 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum894 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149044) =
      [(92309, 2), (92310, 2), (92311, 2)])

/-- Fully split scalar CSR row 149045, above 1193939. -/
theorem row_149045 : ordinaryPi (FullData.A.row (149045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1193939) := ⟨Elkies28.K28Z044.datum901.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (149045 : Fin 149155) 1193939
    Elkies28.K28Z044.datum901.translatedRoot Elkies28.K28Z044.datum902.translatedRoot Elkies28.K28Z044.datum903.translatedRoot
    Elkies28.K28Z044.datum901.exponent Elkies28.K28Z044.datum902.exponent Elkies28.K28Z044.datum903.exponent
    Elkies28.K28Z044.datum901.root Elkies28.K28Z044.datum902.root Elkies28.K28Z044.datum903.root
    92318 92319 92320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum901 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum901 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum901 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum902 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum902 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum902 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum903 ∈ Elkies28.K28C461.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum903 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum903 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨92320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 149045) =
      [(92318, 2), (92319, 2), (92320, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
