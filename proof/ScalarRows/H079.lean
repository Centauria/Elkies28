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
/-- Fully split scalar CSR row 141546, above 576019. -/
theorem row_141546 : ordinaryPi (FullData.A.row (141546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 576019) := ⟨Elkies28.K28Q074.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141546 : Fin 149155) 576019
    Elkies28.K28Q074.datum235.translatedRoot Elkies28.K28Q074.datum236.translatedRoot Elkies28.K28Q074.datum237.translatedRoot
    Elkies28.K28Q074.datum235.exponent Elkies28.K28Q074.datum236.exponent Elkies28.K28Q074.datum237.exponent
    Elkies28.K28Q074.datum235.root Elkies28.K28Q074.datum236.root Elkies28.K28Q074.datum237.root
    47252 47253 47254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum235 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum235 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum235 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum236 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum236 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum237 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum237 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141546) =
      [(47252, 2), (47253, 2), (47254, 2)])

/-- Fully split scalar CSR row 141547, above 576167. -/
theorem row_141547 : ordinaryPi (FullData.A.row (141547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 576167) := ⟨Elkies28.K28Q074.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141547 : Fin 149155) 576167
    Elkies28.K28Q074.datum244.translatedRoot Elkies28.K28Q074.datum245.translatedRoot Elkies28.K28Q074.datum246.translatedRoot
    Elkies28.K28Q074.datum244.exponent Elkies28.K28Q074.datum245.exponent Elkies28.K28Q074.datum246.exponent
    Elkies28.K28Q074.datum244.root Elkies28.K28Q074.datum245.root Elkies28.K28Q074.datum246.root
    47261 47262 47263
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum244 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum244 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum244 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum245 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum245 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum245 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum246 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum246 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47263, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141547) =
      [(47261, 2), (47262, 2), (47263, 2)])

/-- Fully split scalar CSR row 141548, above 576391. -/
theorem row_141548 : ordinaryPi (FullData.A.row (141548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 576391) := ⟨Elkies28.K28Q074.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141548 : Fin 149155) 576391
    Elkies28.K28Q074.datum254.translatedRoot Elkies28.K28Q074.datum255.translatedRoot Elkies28.K28Q074.datum256.translatedRoot
    Elkies28.K28Q074.datum254.exponent Elkies28.K28Q074.datum255.exponent Elkies28.K28Q074.datum256.exponent
    Elkies28.K28Q074.datum254.root Elkies28.K28Q074.datum255.root Elkies28.K28Q074.datum256.root
    47271 47272 47273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum254 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum254 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum255 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum255 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum256 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum256 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141548) =
      [(47271, 2), (47272, 2), (47273, 2)])

/-- Fully split scalar CSR row 141549, above 576469. -/
theorem row_141549 : ordinaryPi (FullData.A.row (141549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 576469) := ⟨Elkies28.K28Q074.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141549 : Fin 149155) 576469
    Elkies28.K28Q074.datum260.translatedRoot Elkies28.K28Q074.datum261.translatedRoot Elkies28.K28Q074.datum262.translatedRoot
    Elkies28.K28Q074.datum260.exponent Elkies28.K28Q074.datum261.exponent Elkies28.K28Q074.datum262.exponent
    Elkies28.K28Q074.datum260.root Elkies28.K28Q074.datum261.root Elkies28.K28Q074.datum262.root
    47277 47278 47279
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum260 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum260 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum260 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum261 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum261 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum261 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum262 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum262 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum262 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47279, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141549) =
      [(47277, 2), (47278, 2), (47279, 2)])

/-- Fully split scalar CSR row 141550, above 576509. -/
theorem row_141550 : ordinaryPi (FullData.A.row (141550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 576509) := ⟨Elkies28.K28Q074.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141550 : Fin 149155) 576509
    Elkies28.K28Q074.datum264.translatedRoot Elkies28.K28Q074.datum265.translatedRoot Elkies28.K28Q074.datum266.translatedRoot
    Elkies28.K28Q074.datum264.exponent Elkies28.K28Q074.datum265.exponent Elkies28.K28Q074.datum266.exponent
    Elkies28.K28Q074.datum264.root Elkies28.K28Q074.datum265.root Elkies28.K28Q074.datum266.root
    47281 47282 47283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum264 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum264 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum264 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum265 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum265 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum265 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum266 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum266 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141550) =
      [(47281, 2), (47282, 2), (47283, 2)])

/-- Fully split scalar CSR row 141551, above 576637. -/
theorem row_141551 : ordinaryPi (FullData.A.row (141551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 576637) := ⟨Elkies28.K28Q074.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141551 : Fin 149155) 576637
    Elkies28.K28Q074.datum271.translatedRoot Elkies28.K28Q074.datum272.translatedRoot Elkies28.K28Q074.datum273.translatedRoot
    Elkies28.K28Q074.datum271.exponent Elkies28.K28Q074.datum272.exponent Elkies28.K28Q074.datum273.exponent
    Elkies28.K28Q074.datum271.root Elkies28.K28Q074.datum272.root Elkies28.K28Q074.datum273.root
    47288 47289 47290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum271 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum271 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum271 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum272 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum272 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum272 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum273 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum273 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141551) =
      [(47288, 2), (47289, 2), (47290, 2)])

/-- Fully split scalar CSR row 141552, above 576659. -/
theorem row_141552 : ordinaryPi (FullData.A.row (141552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 576659) := ⟨Elkies28.K28Q074.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141552 : Fin 149155) 576659
    Elkies28.K28Q074.datum274.translatedRoot Elkies28.K28Q074.datum275.translatedRoot Elkies28.K28Q074.datum276.translatedRoot
    Elkies28.K28Q074.datum274.exponent Elkies28.K28Q074.datum275.exponent Elkies28.K28Q074.datum276.exponent
    Elkies28.K28Q074.datum274.root Elkies28.K28Q074.datum275.root Elkies28.K28Q074.datum276.root
    47291 47292 47293
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum274 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum274 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum275 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum275 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum276 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum276 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47293, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141552) =
      [(47291, 2), (47292, 2), (47293, 2)])

/-- Fully split scalar CSR row 141553, above 576739. -/
theorem row_141553 : ordinaryPi (FullData.A.row (141553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 576739) := ⟨Elkies28.K28Q074.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141553 : Fin 149155) 576739
    Elkies28.K28Q074.datum283.translatedRoot Elkies28.K28Q074.datum284.translatedRoot Elkies28.K28Q074.datum285.translatedRoot
    Elkies28.K28Q074.datum283.exponent Elkies28.K28Q074.datum284.exponent Elkies28.K28Q074.datum285.exponent
    Elkies28.K28Q074.datum283.root Elkies28.K28Q074.datum284.root Elkies28.K28Q074.datum285.root
    47300 47301 47302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum283 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum283 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum283 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum284 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum284 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum284 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum285 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum285 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum285 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141553) =
      [(47300, 2), (47301, 2), (47302, 2)])

/-- Fully split scalar CSR row 141554, above 576757. -/
theorem row_141554 : ordinaryPi (FullData.A.row (141554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 576757) := ⟨Elkies28.K28Q074.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141554 : Fin 149155) 576757
    Elkies28.K28Q074.datum286.translatedRoot Elkies28.K28Q074.datum287.translatedRoot Elkies28.K28Q074.datum288.translatedRoot
    Elkies28.K28Q074.datum286.exponent Elkies28.K28Q074.datum287.exponent Elkies28.K28Q074.datum288.exponent
    Elkies28.K28Q074.datum286.root Elkies28.K28Q074.datum287.root Elkies28.K28Q074.datum288.root
    47303 47304 47305
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum286 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum286 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum287 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum287 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum288 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum288 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47305, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141554) =
      [(47303, 2), (47304, 2), (47305, 2)])

/-- Fully split scalar CSR row 141555, above 576787. -/
theorem row_141555 : ordinaryPi (FullData.A.row (141555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 576787) := ⟨Elkies28.K28Q074.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141555 : Fin 149155) 576787
    Elkies28.K28Q074.datum290.translatedRoot Elkies28.K28Q074.datum291.translatedRoot Elkies28.K28Q074.datum292.translatedRoot
    Elkies28.K28Q074.datum290.exponent Elkies28.K28Q074.datum291.exponent Elkies28.K28Q074.datum292.exponent
    Elkies28.K28Q074.datum290.root Elkies28.K28Q074.datum291.root Elkies28.K28Q074.datum292.root
    47307 47308 47309
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum290 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum290 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum290 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum291 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum291 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum292 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum292 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47309, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141555) =
      [(47307, 2), (47308, 2), (47309, 2)])

/-- Fully split scalar CSR row 141556, above 576949. -/
theorem row_141556 : ordinaryPi (FullData.A.row (141556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 576949) := ⟨Elkies28.K28Q074.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141556 : Fin 149155) 576949
    Elkies28.K28Q074.datum298.translatedRoot Elkies28.K28Q074.datum299.translatedRoot Elkies28.K28Q074.datum300.translatedRoot
    Elkies28.K28Q074.datum298.exponent Elkies28.K28Q074.datum299.exponent Elkies28.K28Q074.datum300.exponent
    Elkies28.K28Q074.datum298.root Elkies28.K28Q074.datum299.root Elkies28.K28Q074.datum300.root
    47315 47316 47317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum298 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum298 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum298 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum299 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum299 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum300 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum300 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum300 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141556) =
      [(47315, 2), (47316, 2), (47317, 2)])

/-- Fully split scalar CSR row 141557, above 577043. -/
theorem row_141557 : ordinaryPi (FullData.A.row (141557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 577043) := ⟨Elkies28.K28Q074.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141557 : Fin 149155) 577043
    Elkies28.K28Q074.datum303.translatedRoot Elkies28.K28Q074.datum304.translatedRoot Elkies28.K28Q074.datum305.translatedRoot
    Elkies28.K28Q074.datum303.exponent Elkies28.K28Q074.datum304.exponent Elkies28.K28Q074.datum305.exponent
    Elkies28.K28Q074.datum303.root Elkies28.K28Q074.datum304.root Elkies28.K28Q074.datum305.root
    47320 47321 47322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum303 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum303 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum303 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum304 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum304 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum305 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum305 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141557) =
      [(47320, 2), (47321, 2), (47322, 2)])

/-- Fully split scalar CSR row 141558, above 577067. -/
theorem row_141558 : ordinaryPi (FullData.A.row (141558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 577067) := ⟨Elkies28.K28Q074.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141558 : Fin 149155) 577067
    Elkies28.K28Q074.datum307.translatedRoot Elkies28.K28Q074.datum308.translatedRoot Elkies28.K28Q074.datum309.translatedRoot
    Elkies28.K28Q074.datum307.exponent Elkies28.K28Q074.datum308.exponent Elkies28.K28Q074.datum309.exponent
    Elkies28.K28Q074.datum307.root Elkies28.K28Q074.datum308.root Elkies28.K28Q074.datum309.root
    47324 47325 47326
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum307 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum307 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum308 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum308 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum309 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum309 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47326, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141558) =
      [(47324, 2), (47325, 2), (47326, 2)])

/-- Fully split scalar CSR row 141559, above 577081. -/
theorem row_141559 : ordinaryPi (FullData.A.row (141559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 577081) := ⟨Elkies28.K28Q074.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141559 : Fin 149155) 577081
    Elkies28.K28Q074.datum311.translatedRoot Elkies28.K28Q074.datum312.translatedRoot Elkies28.K28Q074.datum313.translatedRoot
    Elkies28.K28Q074.datum311.exponent Elkies28.K28Q074.datum312.exponent Elkies28.K28Q074.datum313.exponent
    Elkies28.K28Q074.datum311.root Elkies28.K28Q074.datum312.root Elkies28.K28Q074.datum313.root
    47328 47329 47330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum311 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum311 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum312 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum312 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum313 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum313 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141559) =
      [(47328, 2), (47329, 2), (47330, 2)])

/-- Fully split scalar CSR row 141560, above 577427. -/
theorem row_141560 : ordinaryPi (FullData.A.row (141560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 577427) := ⟨Elkies28.K28Q074.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141560 : Fin 149155) 577427
    Elkies28.K28Q074.datum330.translatedRoot Elkies28.K28Q074.datum331.translatedRoot Elkies28.K28Q074.datum332.translatedRoot
    Elkies28.K28Q074.datum330.exponent Elkies28.K28Q074.datum331.exponent Elkies28.K28Q074.datum332.exponent
    Elkies28.K28Q074.datum330.root Elkies28.K28Q074.datum331.root Elkies28.K28Q074.datum332.root
    47347 47348 47349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum330 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum330 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum331 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum331 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum332 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum332 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141560) =
      [(47347, 2), (47348, 2), (47349, 2)])

/-- Fully split scalar CSR row 141561, above 577457. -/
theorem row_141561 : ordinaryPi (FullData.A.row (141561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 577457) := ⟨Elkies28.K28Q074.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141561 : Fin 149155) 577457
    Elkies28.K28Q074.datum333.translatedRoot Elkies28.K28Q074.datum334.translatedRoot Elkies28.K28Q074.datum335.translatedRoot
    Elkies28.K28Q074.datum333.exponent Elkies28.K28Q074.datum334.exponent Elkies28.K28Q074.datum335.exponent
    Elkies28.K28Q074.datum333.root Elkies28.K28Q074.datum334.root Elkies28.K28Q074.datum335.root
    47350 47351 47352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum333 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum333 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum333 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum334 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum334 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum334 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum335 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum335 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum335 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141561) =
      [(47350, 2), (47351, 2), (47352, 2)])

/-- Fully split scalar CSR row 141562, above 577523. -/
theorem row_141562 : ordinaryPi (FullData.A.row (141562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 577523) := ⟨Elkies28.K28Q074.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141562 : Fin 149155) 577523
    Elkies28.K28Q074.datum340.translatedRoot Elkies28.K28Q074.datum341.translatedRoot Elkies28.K28Q074.datum342.translatedRoot
    Elkies28.K28Q074.datum340.exponent Elkies28.K28Q074.datum341.exponent Elkies28.K28Q074.datum342.exponent
    Elkies28.K28Q074.datum340.root Elkies28.K28Q074.datum341.root Elkies28.K28Q074.datum342.root
    47357 47358 47359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum340 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum340 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum341 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum341 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum342 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum342 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum342 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141562) =
      [(47357, 2), (47358, 2), (47359, 2)])

/-- Fully split scalar CSR row 141563, above 577537. -/
theorem row_141563 : ordinaryPi (FullData.A.row (141563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 577537) := ⟨Elkies28.K28Q074.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141563 : Fin 149155) 577537
    Elkies28.K28Q074.datum344.translatedRoot Elkies28.K28Q074.datum345.translatedRoot Elkies28.K28Q074.datum346.translatedRoot
    Elkies28.K28Q074.datum344.exponent Elkies28.K28Q074.datum345.exponent Elkies28.K28Q074.datum346.exponent
    Elkies28.K28Q074.datum344.root Elkies28.K28Q074.datum345.root Elkies28.K28Q074.datum346.root
    47361 47362 47363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum344 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum344 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum344 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum345 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum345 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum346 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum346 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum346 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141563) =
      [(47361, 2), (47362, 2), (47363, 2)])

/-- Fully split scalar CSR row 141564, above 577879. -/
theorem row_141564 : ordinaryPi (FullData.A.row (141564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 577879) := ⟨Elkies28.K28Q074.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141564 : Fin 149155) 577879
    Elkies28.K28Q074.datum359.translatedRoot Elkies28.K28Q074.datum360.translatedRoot Elkies28.K28Q074.datum361.translatedRoot
    Elkies28.K28Q074.datum359.exponent Elkies28.K28Q074.datum360.exponent Elkies28.K28Q074.datum361.exponent
    Elkies28.K28Q074.datum359.root Elkies28.K28Q074.datum360.root Elkies28.K28Q074.datum361.root
    47376 47377 47378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum359 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum359 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum359 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum360 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum360 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum360 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum361 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum361 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141564) =
      [(47376, 2), (47377, 2), (47378, 2)])

/-- Fully split scalar CSR row 141565, above 577939. -/
theorem row_141565 : ordinaryPi (FullData.A.row (141565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 577939) := ⟨Elkies28.K28Q074.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141565 : Fin 149155) 577939
    Elkies28.K28Q074.datum367.translatedRoot Elkies28.K28Q074.datum368.translatedRoot Elkies28.K28Q074.datum369.translatedRoot
    Elkies28.K28Q074.datum367.exponent Elkies28.K28Q074.datum368.exponent Elkies28.K28Q074.datum369.exponent
    Elkies28.K28Q074.datum367.root Elkies28.K28Q074.datum368.root Elkies28.K28Q074.datum369.root
    47384 47385 47386
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum367 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum367 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum367 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum368 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum368 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum369 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum369 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47386, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141565) =
      [(47384, 2), (47385, 2), (47386, 2)])

/-- Fully split scalar CSR row 141566, above 578063. -/
theorem row_141566 : ordinaryPi (FullData.A.row (141566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578063) := ⟨Elkies28.K28Q074.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141566 : Fin 149155) 578063
    Elkies28.K28Q074.datum373.translatedRoot Elkies28.K28Q074.datum374.translatedRoot Elkies28.K28Q074.datum375.translatedRoot
    Elkies28.K28Q074.datum373.exponent Elkies28.K28Q074.datum374.exponent Elkies28.K28Q074.datum375.exponent
    Elkies28.K28Q074.datum373.root Elkies28.K28Q074.datum374.root Elkies28.K28Q074.datum375.root
    47390 47391 47392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum373 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum373 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum373 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum374 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum374 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum374 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum375 ∈ Elkies28.K28C236.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum375 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141566) =
      [(47390, 2), (47391, 2), (47392, 2)])

/-- Fully split scalar CSR row 141567, above 578299. -/
theorem row_141567 : ordinaryPi (FullData.A.row (141567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578299) := ⟨Elkies28.K28Q074.datum385.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141567 : Fin 149155) 578299
    Elkies28.K28Q074.datum385.translatedRoot Elkies28.K28Q074.datum386.translatedRoot Elkies28.K28Q074.datum387.translatedRoot
    Elkies28.K28Q074.datum385.exponent Elkies28.K28Q074.datum386.exponent Elkies28.K28Q074.datum387.exponent
    Elkies28.K28Q074.datum385.root Elkies28.K28Q074.datum386.root Elkies28.K28Q074.datum387.root
    47402 47403 47404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum385 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum385 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum385 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum386 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum386 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum386 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum387 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum387 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum387 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141567) =
      [(47402, 2), (47403, 2), (47404, 2)])

/-- Fully split scalar CSR row 141568, above 578407. -/
theorem row_141568 : ordinaryPi (FullData.A.row (141568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578407) := ⟨Elkies28.K28Q074.datum395.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141568 : Fin 149155) 578407
    Elkies28.K28Q074.datum395.translatedRoot Elkies28.K28Q074.datum396.translatedRoot Elkies28.K28Q074.datum397.translatedRoot
    Elkies28.K28Q074.datum395.exponent Elkies28.K28Q074.datum396.exponent Elkies28.K28Q074.datum397.exponent
    Elkies28.K28Q074.datum395.root Elkies28.K28Q074.datum396.root Elkies28.K28Q074.datum397.root
    47412 47413 47414
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum395 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum395 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum395 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum396 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum396 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum396 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum397 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum397 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum397 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47414, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141568) =
      [(47412, 2), (47413, 2), (47414, 2)])

/-- Fully split scalar CSR row 141569, above 578419. -/
theorem row_141569 : ordinaryPi (FullData.A.row (141569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578419) := ⟨Elkies28.K28Q074.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141569 : Fin 149155) 578419
    Elkies28.K28Q074.datum398.translatedRoot Elkies28.K28Q074.datum399.translatedRoot Elkies28.K28Z000.datum000.translatedRoot
    Elkies28.K28Q074.datum398.exponent Elkies28.K28Q074.datum399.exponent Elkies28.K28Z000.datum000.exponent
    Elkies28.K28Q074.datum398.root Elkies28.K28Q074.datum399.root Elkies28.K28Z000.datum000.root
    47415 47416 47417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum398 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum398 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum398 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum399 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum399 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum399 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q074.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum000 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum000 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum000 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141569) =
      [(47415, 2), (47416, 2), (47417, 2)])

/-- Fully split scalar CSR row 141570, above 578453. -/
theorem row_141570 : ordinaryPi (FullData.A.row (141570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578453) := ⟨Elkies28.K28Z000.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141570 : Fin 149155) 578453
    Elkies28.K28Z000.datum002.translatedRoot Elkies28.K28Z000.datum003.translatedRoot Elkies28.K28Z000.datum004.translatedRoot
    Elkies28.K28Z000.datum002.exponent Elkies28.K28Z000.datum003.exponent Elkies28.K28Z000.datum004.exponent
    Elkies28.K28Z000.datum002.root Elkies28.K28Z000.datum003.root Elkies28.K28Z000.datum004.root
    47419 47420 47421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum002 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum002 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum002 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum003 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum003 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum003 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum004 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum004 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum004 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141570) =
      [(47419, 2), (47420, 2), (47421, 2)])

/-- Fully split scalar CSR row 141571, above 578563. -/
theorem row_141571 : ordinaryPi (FullData.A.row (141571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578563) := ⟨Elkies28.K28Z000.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141571 : Fin 149155) 578563
    Elkies28.K28Z000.datum010.translatedRoot Elkies28.K28Z000.datum011.translatedRoot Elkies28.K28Z000.datum012.translatedRoot
    Elkies28.K28Z000.datum010.exponent Elkies28.K28Z000.datum011.exponent Elkies28.K28Z000.datum012.exponent
    Elkies28.K28Z000.datum010.root Elkies28.K28Z000.datum011.root Elkies28.K28Z000.datum012.root
    47427 47428 47429
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum010 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum010 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum010 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum011 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum011 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum011 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum012 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum012 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum012 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47429, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141571) =
      [(47427, 2), (47428, 2), (47429, 2)])

/-- Fully split scalar CSR row 141572, above 578621. -/
theorem row_141572 : ordinaryPi (FullData.A.row (141572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578621) := ⟨Elkies28.K28Z000.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141572 : Fin 149155) 578621
    Elkies28.K28Z000.datum018.translatedRoot Elkies28.K28Z000.datum019.translatedRoot Elkies28.K28Z000.datum020.translatedRoot
    Elkies28.K28Z000.datum018.exponent Elkies28.K28Z000.datum019.exponent Elkies28.K28Z000.datum020.exponent
    Elkies28.K28Z000.datum018.root Elkies28.K28Z000.datum019.root Elkies28.K28Z000.datum020.root
    47435 47436 47437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum018 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum018 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum018 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum019 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum019 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum020 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum020 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141572) =
      [(47435, 2), (47436, 2), (47437, 2)])

/-- Fully split scalar CSR row 141573, above 578647. -/
theorem row_141573 : ordinaryPi (FullData.A.row (141573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578647) := ⟨Elkies28.K28Z000.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141573 : Fin 149155) 578647
    Elkies28.K28Z000.datum021.translatedRoot Elkies28.K28Z000.datum022.translatedRoot Elkies28.K28Z000.datum023.translatedRoot
    Elkies28.K28Z000.datum021.exponent Elkies28.K28Z000.datum022.exponent Elkies28.K28Z000.datum023.exponent
    Elkies28.K28Z000.datum021.root Elkies28.K28Z000.datum022.root Elkies28.K28Z000.datum023.root
    47438 47439 47440
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum021 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum021 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum021 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum022 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum022 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum022 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum023 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum023 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum023 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47440, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141573) =
      [(47438, 2), (47439, 2), (47440, 2)])

/-- Fully split scalar CSR row 141574, above 578659. -/
theorem row_141574 : ordinaryPi (FullData.A.row (141574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578659) := ⟨Elkies28.K28Z000.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141574 : Fin 149155) 578659
    Elkies28.K28Z000.datum024.translatedRoot Elkies28.K28Z000.datum025.translatedRoot Elkies28.K28Z000.datum026.translatedRoot
    Elkies28.K28Z000.datum024.exponent Elkies28.K28Z000.datum025.exponent Elkies28.K28Z000.datum026.exponent
    Elkies28.K28Z000.datum024.root Elkies28.K28Z000.datum025.root Elkies28.K28Z000.datum026.root
    47441 47442 47443
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum024 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum024 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum024 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum025 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum025 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum025 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum026 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum026 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum026 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47443, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141574) =
      [(47441, 2), (47442, 2), (47443, 2)])

/-- Fully split scalar CSR row 141575, above 578701. -/
theorem row_141575 : ordinaryPi (FullData.A.row (141575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578701) := ⟨Elkies28.K28Z000.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141575 : Fin 149155) 578701
    Elkies28.K28Z000.datum029.translatedRoot Elkies28.K28Z000.datum030.translatedRoot Elkies28.K28Z000.datum031.translatedRoot
    Elkies28.K28Z000.datum029.exponent Elkies28.K28Z000.datum030.exponent Elkies28.K28Z000.datum031.exponent
    Elkies28.K28Z000.datum029.root Elkies28.K28Z000.datum030.root Elkies28.K28Z000.datum031.root
    47446 47447 47448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum029 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum029 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum029 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum030 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum030 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum030 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum031 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum031 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum031 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141575) =
      [(47446, 2), (47447, 2), (47448, 2)])

/-- Fully split scalar CSR row 141576, above 578729. -/
theorem row_141576 : ordinaryPi (FullData.A.row (141576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578729) := ⟨Elkies28.K28Z000.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141576 : Fin 149155) 578729
    Elkies28.K28Z000.datum033.translatedRoot Elkies28.K28Z000.datum034.translatedRoot Elkies28.K28Z000.datum035.translatedRoot
    Elkies28.K28Z000.datum033.exponent Elkies28.K28Z000.datum034.exponent Elkies28.K28Z000.datum035.exponent
    Elkies28.K28Z000.datum033.root Elkies28.K28Z000.datum034.root Elkies28.K28Z000.datum035.root
    47450 47451 47452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum033 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum033 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum033 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum034 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum034 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum034 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum035 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum035 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum035 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141576) =
      [(47450, 2), (47451, 2), (47452, 2)])

/-- Fully split scalar CSR row 141577, above 578779. -/
theorem row_141577 : ordinaryPi (FullData.A.row (141577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578779) := ⟨Elkies28.K28Z000.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141577 : Fin 149155) 578779
    Elkies28.K28Z000.datum038.translatedRoot Elkies28.K28Z000.datum039.translatedRoot Elkies28.K28Z000.datum040.translatedRoot
    Elkies28.K28Z000.datum038.exponent Elkies28.K28Z000.datum039.exponent Elkies28.K28Z000.datum040.exponent
    Elkies28.K28Z000.datum038.root Elkies28.K28Z000.datum039.root Elkies28.K28Z000.datum040.root
    47455 47456 47457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum038 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum038 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum038 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum039 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum039 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum039 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum040 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum040 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum040 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141577) =
      [(47455, 2), (47456, 2), (47457, 2)])

/-- Fully split scalar CSR row 141578, above 578819. -/
theorem row_141578 : ordinaryPi (FullData.A.row (141578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578819) := ⟨Elkies28.K28Z000.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141578 : Fin 149155) 578819
    Elkies28.K28Z000.datum041.translatedRoot Elkies28.K28Z000.datum042.translatedRoot Elkies28.K28Z000.datum043.translatedRoot
    Elkies28.K28Z000.datum041.exponent Elkies28.K28Z000.datum042.exponent Elkies28.K28Z000.datum043.exponent
    Elkies28.K28Z000.datum041.root Elkies28.K28Z000.datum042.root Elkies28.K28Z000.datum043.root
    47458 47459 47460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum041 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum041 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum042 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum042 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum043 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum043 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum043 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141578) =
      [(47458, 2), (47459, 2), (47460, 2)])

/-- Fully split scalar CSR row 141579, above 578821. -/
theorem row_141579 : ordinaryPi (FullData.A.row (141579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578821) := ⟨Elkies28.K28Z000.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141579 : Fin 149155) 578821
    Elkies28.K28Z000.datum044.translatedRoot Elkies28.K28Z000.datum045.translatedRoot Elkies28.K28Z000.datum046.translatedRoot
    Elkies28.K28Z000.datum044.exponent Elkies28.K28Z000.datum045.exponent Elkies28.K28Z000.datum046.exponent
    Elkies28.K28Z000.datum044.root Elkies28.K28Z000.datum045.root Elkies28.K28Z000.datum046.root
    47461 47462 47463
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum044 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum044 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum044 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum045 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum045 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum045 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum046 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum046 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum046 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47463, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141579) =
      [(47461, 2), (47462, 2), (47463, 2)])

/-- Fully split scalar CSR row 141580, above 578827. -/
theorem row_141580 : ordinaryPi (FullData.A.row (141580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578827) := ⟨Elkies28.K28Z000.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141580 : Fin 149155) 578827
    Elkies28.K28Z000.datum047.translatedRoot Elkies28.K28Z000.datum048.translatedRoot Elkies28.K28Z000.datum049.translatedRoot
    Elkies28.K28Z000.datum047.exponent Elkies28.K28Z000.datum048.exponent Elkies28.K28Z000.datum049.exponent
    Elkies28.K28Z000.datum047.root Elkies28.K28Z000.datum048.root Elkies28.K28Z000.datum049.root
    47464 47465 47466
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum047 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum047 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum048 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum048 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum048 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum049 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum049 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum049 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47466, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141580) =
      [(47464, 2), (47465, 2), (47466, 2)])

/-- Fully split scalar CSR row 141581, above 578839. -/
theorem row_141581 : ordinaryPi (FullData.A.row (141581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578839) := ⟨Elkies28.K28Z000.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141581 : Fin 149155) 578839
    Elkies28.K28Z000.datum050.translatedRoot Elkies28.K28Z000.datum051.translatedRoot Elkies28.K28Z000.datum052.translatedRoot
    Elkies28.K28Z000.datum050.exponent Elkies28.K28Z000.datum051.exponent Elkies28.K28Z000.datum052.exponent
    Elkies28.K28Z000.datum050.root Elkies28.K28Z000.datum051.root Elkies28.K28Z000.datum052.root
    47467 47468 47469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum050 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum050 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum050 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum051 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum051 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum051 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum052 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum052 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum052 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141581) =
      [(47467, 2), (47468, 2), (47469, 2)])

/-- Fully split scalar CSR row 141582, above 578957. -/
theorem row_141582 : ordinaryPi (FullData.A.row (141582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578957) := ⟨Elkies28.K28Z000.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141582 : Fin 149155) 578957
    Elkies28.K28Z000.datum055.translatedRoot Elkies28.K28Z000.datum056.translatedRoot Elkies28.K28Z000.datum057.translatedRoot
    Elkies28.K28Z000.datum055.exponent Elkies28.K28Z000.datum056.exponent Elkies28.K28Z000.datum057.exponent
    Elkies28.K28Z000.datum055.root Elkies28.K28Z000.datum056.root Elkies28.K28Z000.datum057.root
    47472 47473 47474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum055 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum055 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum055 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum056 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum056 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum056 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum057 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum057 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum057 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141582) =
      [(47472, 2), (47473, 2), (47474, 2)])

/-- Fully split scalar CSR row 141583, above 578999. -/
theorem row_141583 : ordinaryPi (FullData.A.row (141583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 578999) := ⟨Elkies28.K28Z000.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141583 : Fin 149155) 578999
    Elkies28.K28Z000.datum058.translatedRoot Elkies28.K28Z000.datum059.translatedRoot Elkies28.K28Z000.datum060.translatedRoot
    Elkies28.K28Z000.datum058.exponent Elkies28.K28Z000.datum059.exponent Elkies28.K28Z000.datum060.exponent
    Elkies28.K28Z000.datum058.root Elkies28.K28Z000.datum059.root Elkies28.K28Z000.datum060.root
    47475 47476 47477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum058 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum058 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum059 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum059 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum059 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum060 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum060 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum060 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141583) =
      [(47475, 2), (47476, 2), (47477, 2)])

/-- Fully split scalar CSR row 141584, above 579263. -/
theorem row_141584 : ordinaryPi (FullData.A.row (141584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579263) := ⟨Elkies28.K28Z000.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141584 : Fin 149155) 579263
    Elkies28.K28Z000.datum070.translatedRoot Elkies28.K28Z000.datum071.translatedRoot Elkies28.K28Z000.datum072.translatedRoot
    Elkies28.K28Z000.datum070.exponent Elkies28.K28Z000.datum071.exponent Elkies28.K28Z000.datum072.exponent
    Elkies28.K28Z000.datum070.root Elkies28.K28Z000.datum071.root Elkies28.K28Z000.datum072.root
    47487 47488 47489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum070 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum070 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum070 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum071 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum071 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum071 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum072 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum072 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum072 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141584) =
      [(47487, 2), (47488, 2), (47489, 2)])

/-- Fully split scalar CSR row 141585, above 579281. -/
theorem row_141585 : ordinaryPi (FullData.A.row (141585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579281) := ⟨Elkies28.K28Z000.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141585 : Fin 149155) 579281
    Elkies28.K28Z000.datum073.translatedRoot Elkies28.K28Z000.datum074.translatedRoot Elkies28.K28Z000.datum075.translatedRoot
    Elkies28.K28Z000.datum073.exponent Elkies28.K28Z000.datum074.exponent Elkies28.K28Z000.datum075.exponent
    Elkies28.K28Z000.datum073.root Elkies28.K28Z000.datum074.root Elkies28.K28Z000.datum075.root
    47490 47491 47492
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum073 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum073 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum074 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum074 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum075 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum075 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum075 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47492, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141585) =
      [(47490, 2), (47491, 2), (47492, 2)])

/-- Fully split scalar CSR row 141586, above 579379. -/
theorem row_141586 : ordinaryPi (FullData.A.row (141586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579379) := ⟨Elkies28.K28Z000.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141586 : Fin 149155) 579379
    Elkies28.K28Z000.datum080.translatedRoot Elkies28.K28Z000.datum081.translatedRoot Elkies28.K28Z000.datum082.translatedRoot
    Elkies28.K28Z000.datum080.exponent Elkies28.K28Z000.datum081.exponent Elkies28.K28Z000.datum082.exponent
    Elkies28.K28Z000.datum080.root Elkies28.K28Z000.datum081.root Elkies28.K28Z000.datum082.root
    47497 47498 47499
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum080 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum080 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum080 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum081 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum081 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum081 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum082 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum082 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum082 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47499, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141586) =
      [(47497, 2), (47498, 2), (47499, 2)])

/-- Fully split scalar CSR row 141587, above 579407. -/
theorem row_141587 : ordinaryPi (FullData.A.row (141587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579407) := ⟨Elkies28.K28Z000.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141587 : Fin 149155) 579407
    Elkies28.K28Z000.datum083.translatedRoot Elkies28.K28Z000.datum084.translatedRoot Elkies28.K28Z000.datum085.translatedRoot
    Elkies28.K28Z000.datum083.exponent Elkies28.K28Z000.datum084.exponent Elkies28.K28Z000.datum085.exponent
    Elkies28.K28Z000.datum083.root Elkies28.K28Z000.datum084.root Elkies28.K28Z000.datum085.root
    47500 47501 47502
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum083 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum083 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum084 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum084 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum085 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum085 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47502, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141587) =
      [(47500, 2), (47501, 2), (47502, 2)])

/-- Fully split scalar CSR row 141588, above 579427. -/
theorem row_141588 : ordinaryPi (FullData.A.row (141588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579427) := ⟨Elkies28.K28Z000.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141588 : Fin 149155) 579427
    Elkies28.K28Z000.datum087.translatedRoot Elkies28.K28Z000.datum088.translatedRoot Elkies28.K28Z000.datum089.translatedRoot
    Elkies28.K28Z000.datum087.exponent Elkies28.K28Z000.datum088.exponent Elkies28.K28Z000.datum089.exponent
    Elkies28.K28Z000.datum087.root Elkies28.K28Z000.datum088.root Elkies28.K28Z000.datum089.root
    47504 47505 47506
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum087 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum087 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum088 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum088 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum088 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum089 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum089 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum089 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47506, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141588) =
      [(47504, 2), (47505, 2), (47506, 2)])

/-- Fully split scalar CSR row 141589, above 579473. -/
theorem row_141589 : ordinaryPi (FullData.A.row (141589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579473) := ⟨Elkies28.K28Z000.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141589 : Fin 149155) 579473
    Elkies28.K28Z000.datum092.translatedRoot Elkies28.K28Z000.datum093.translatedRoot Elkies28.K28Z000.datum094.translatedRoot
    Elkies28.K28Z000.datum092.exponent Elkies28.K28Z000.datum093.exponent Elkies28.K28Z000.datum094.exponent
    Elkies28.K28Z000.datum092.root Elkies28.K28Z000.datum093.root Elkies28.K28Z000.datum094.root
    47509 47510 47511
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum092 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum092 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum093 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum093 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum093 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum094 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum094 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum094 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47511, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141589) =
      [(47509, 2), (47510, 2), (47511, 2)])

/-- Fully split scalar CSR row 141590, above 579497. -/
theorem row_141590 : ordinaryPi (FullData.A.row (141590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579497) := ⟨Elkies28.K28Z000.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141590 : Fin 149155) 579497
    Elkies28.K28Z000.datum095.translatedRoot Elkies28.K28Z000.datum096.translatedRoot Elkies28.K28Z000.datum097.translatedRoot
    Elkies28.K28Z000.datum095.exponent Elkies28.K28Z000.datum096.exponent Elkies28.K28Z000.datum097.exponent
    Elkies28.K28Z000.datum095.root Elkies28.K28Z000.datum096.root Elkies28.K28Z000.datum097.root
    47512 47513 47514
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum095 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum095 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum095 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum096 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum096 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum096 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum097 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum097 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum097 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47514, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141590) =
      [(47512, 2), (47513, 2), (47514, 2)])

/-- Fully split scalar CSR row 141591, above 579521. -/
theorem row_141591 : ordinaryPi (FullData.A.row (141591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579521) := ⟨Elkies28.K28Z000.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141591 : Fin 149155) 579521
    Elkies28.K28Z000.datum099.translatedRoot Elkies28.K28Z000.datum100.translatedRoot Elkies28.K28Z000.datum101.translatedRoot
    Elkies28.K28Z000.datum099.exponent Elkies28.K28Z000.datum100.exponent Elkies28.K28Z000.datum101.exponent
    Elkies28.K28Z000.datum099.root Elkies28.K28Z000.datum100.root Elkies28.K28Z000.datum101.root
    47516 47517 47518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum099 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum099 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum100 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum100 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum101 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum101 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141591) =
      [(47516, 2), (47517, 2), (47518, 2)])

/-- Fully split scalar CSR row 141592, above 579563. -/
theorem row_141592 : ordinaryPi (FullData.A.row (141592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579563) := ⟨Elkies28.K28Z000.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141592 : Fin 149155) 579563
    Elkies28.K28Z000.datum105.translatedRoot Elkies28.K28Z000.datum106.translatedRoot Elkies28.K28Z000.datum107.translatedRoot
    Elkies28.K28Z000.datum105.exponent Elkies28.K28Z000.datum106.exponent Elkies28.K28Z000.datum107.exponent
    Elkies28.K28Z000.datum105.root Elkies28.K28Z000.datum106.root Elkies28.K28Z000.datum107.root
    47522 47523 47524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum105 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum105 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum106 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum106 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum107 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum107 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141592) =
      [(47522, 2), (47523, 2), (47524, 2)])

/-- Fully split scalar CSR row 141593, above 579569. -/
theorem row_141593 : ordinaryPi (FullData.A.row (141593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579569) := ⟨Elkies28.K28Z000.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141593 : Fin 149155) 579569
    Elkies28.K28Z000.datum108.translatedRoot Elkies28.K28Z000.datum109.translatedRoot Elkies28.K28Z000.datum110.translatedRoot
    Elkies28.K28Z000.datum108.exponent Elkies28.K28Z000.datum109.exponent Elkies28.K28Z000.datum110.exponent
    Elkies28.K28Z000.datum108.root Elkies28.K28Z000.datum109.root Elkies28.K28Z000.datum110.root
    47525 47526 47527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum108 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum108 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum109 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum109 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum109 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum110 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum110 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum110 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141593) =
      [(47525, 2), (47526, 2), (47527, 2)])

/-- Fully split scalar CSR row 141594, above 579571. -/
theorem row_141594 : ordinaryPi (FullData.A.row (141594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579571) := ⟨Elkies28.K28Z000.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141594 : Fin 149155) 579571
    Elkies28.K28Z000.datum111.translatedRoot Elkies28.K28Z000.datum112.translatedRoot Elkies28.K28Z000.datum113.translatedRoot
    Elkies28.K28Z000.datum111.exponent Elkies28.K28Z000.datum112.exponent Elkies28.K28Z000.datum113.exponent
    Elkies28.K28Z000.datum111.root Elkies28.K28Z000.datum112.root Elkies28.K28Z000.datum113.root
    47528 47529 47530
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum111 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum111 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum111 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum112 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum112 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum113 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum113 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum113 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47530, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141594) =
      [(47528, 2), (47529, 2), (47530, 2)])

/-- Fully split scalar CSR row 141595, above 579587. -/
theorem row_141595 : ordinaryPi (FullData.A.row (141595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579587) := ⟨Elkies28.K28Z000.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141595 : Fin 149155) 579587
    Elkies28.K28Z000.datum115.translatedRoot Elkies28.K28Z000.datum116.translatedRoot Elkies28.K28Z000.datum117.translatedRoot
    Elkies28.K28Z000.datum115.exponent Elkies28.K28Z000.datum116.exponent Elkies28.K28Z000.datum117.exponent
    Elkies28.K28Z000.datum115.root Elkies28.K28Z000.datum116.root Elkies28.K28Z000.datum117.root
    47532 47533 47534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum115 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum115 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum115 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum116 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum116 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum117 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum117 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141595) =
      [(47532, 2), (47533, 2), (47534, 2)])

/-- Fully split scalar CSR row 141596, above 579757. -/
theorem row_141596 : ordinaryPi (FullData.A.row (141596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579757) := ⟨Elkies28.K28Z000.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141596 : Fin 149155) 579757
    Elkies28.K28Z000.datum125.translatedRoot Elkies28.K28Z000.datum126.translatedRoot Elkies28.K28Z000.datum127.translatedRoot
    Elkies28.K28Z000.datum125.exponent Elkies28.K28Z000.datum126.exponent Elkies28.K28Z000.datum127.exponent
    Elkies28.K28Z000.datum125.root Elkies28.K28Z000.datum126.root Elkies28.K28Z000.datum127.root
    47542 47543 47544
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum125 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum125 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum125 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum126 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum126 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum126 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum127 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum127 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum127 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47544, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141596) =
      [(47542, 2), (47543, 2), (47544, 2)])

/-- Fully split scalar CSR row 141597, above 579809. -/
theorem row_141597 : ordinaryPi (FullData.A.row (141597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579809) := ⟨Elkies28.K28Z000.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141597 : Fin 149155) 579809
    Elkies28.K28Z000.datum129.translatedRoot Elkies28.K28Z000.datum130.translatedRoot Elkies28.K28Z000.datum131.translatedRoot
    Elkies28.K28Z000.datum129.exponent Elkies28.K28Z000.datum130.exponent Elkies28.K28Z000.datum131.exponent
    Elkies28.K28Z000.datum129.root Elkies28.K28Z000.datum130.root Elkies28.K28Z000.datum131.root
    47546 47547 47548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum129 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum129 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum130 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum130 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum131 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum131 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141597) =
      [(47546, 2), (47547, 2), (47548, 2)])

/-- Fully split scalar CSR row 141598, above 579829. -/
theorem row_141598 : ordinaryPi (FullData.A.row (141598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579829) := ⟨Elkies28.K28Z000.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141598 : Fin 149155) 579829
    Elkies28.K28Z000.datum132.translatedRoot Elkies28.K28Z000.datum133.translatedRoot Elkies28.K28Z000.datum134.translatedRoot
    Elkies28.K28Z000.datum132.exponent Elkies28.K28Z000.datum133.exponent Elkies28.K28Z000.datum134.exponent
    Elkies28.K28Z000.datum132.root Elkies28.K28Z000.datum133.root Elkies28.K28Z000.datum134.root
    47549 47550 47551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum132 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum132 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum133 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum133 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum134 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum134 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141598) =
      [(47549, 2), (47550, 2), (47551, 2)])

/-- Fully split scalar CSR row 141599, above 579877. -/
theorem row_141599 : ordinaryPi (FullData.A.row (141599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579877) := ⟨Elkies28.K28Z000.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141599 : Fin 149155) 579877
    Elkies28.K28Z000.datum137.translatedRoot Elkies28.K28Z000.datum138.translatedRoot Elkies28.K28Z000.datum139.translatedRoot
    Elkies28.K28Z000.datum137.exponent Elkies28.K28Z000.datum138.exponent Elkies28.K28Z000.datum139.exponent
    Elkies28.K28Z000.datum137.root Elkies28.K28Z000.datum138.root Elkies28.K28Z000.datum139.root
    47554 47555 47556
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum137 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum137 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum137 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum138 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum138 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum138 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum139 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum139 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum139 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47556, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141599) =
      [(47554, 2), (47555, 2), (47556, 2)])

/-- Fully split scalar CSR row 141600, above 579949. -/
theorem row_141600 : ordinaryPi (FullData.A.row (141600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579949) := ⟨Elkies28.K28Z000.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141600 : Fin 149155) 579949
    Elkies28.K28Z000.datum141.translatedRoot Elkies28.K28Z000.datum142.translatedRoot Elkies28.K28Z000.datum143.translatedRoot
    Elkies28.K28Z000.datum141.exponent Elkies28.K28Z000.datum142.exponent Elkies28.K28Z000.datum143.exponent
    Elkies28.K28Z000.datum141.root Elkies28.K28Z000.datum142.root Elkies28.K28Z000.datum143.root
    47558 47559 47560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum141 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum141 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum141 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum142 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum142 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum142 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum143 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum143 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum143 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141600) =
      [(47558, 2), (47559, 2), (47560, 2)])

/-- Fully split scalar CSR row 141601, above 579961. -/
theorem row_141601 : ordinaryPi (FullData.A.row (141601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579961) := ⟨Elkies28.K28Z000.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141601 : Fin 149155) 579961
    Elkies28.K28Z000.datum144.translatedRoot Elkies28.K28Z000.datum145.translatedRoot Elkies28.K28Z000.datum146.translatedRoot
    Elkies28.K28Z000.datum144.exponent Elkies28.K28Z000.datum145.exponent Elkies28.K28Z000.datum146.exponent
    Elkies28.K28Z000.datum144.root Elkies28.K28Z000.datum145.root Elkies28.K28Z000.datum146.root
    47561 47562 47563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum144 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum144 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum144 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum145 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum145 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum145 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum146 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum146 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum146 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141601) =
      [(47561, 2), (47562, 2), (47563, 2)])

/-- Fully split scalar CSR row 141602, above 579967. -/
theorem row_141602 : ordinaryPi (FullData.A.row (141602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 579967) := ⟨Elkies28.K28Z000.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141602 : Fin 149155) 579967
    Elkies28.K28Z000.datum147.translatedRoot Elkies28.K28Z000.datum148.translatedRoot Elkies28.K28Z000.datum149.translatedRoot
    Elkies28.K28Z000.datum147.exponent Elkies28.K28Z000.datum148.exponent Elkies28.K28Z000.datum149.exponent
    Elkies28.K28Z000.datum147.root Elkies28.K28Z000.datum148.root Elkies28.K28Z000.datum149.root
    47564 47565 47566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum147 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum147 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum147 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum148 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum148 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum149 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum149 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141602) =
      [(47564, 2), (47565, 2), (47566, 2)])

/-- Fully split scalar CSR row 141603, above 580079. -/
theorem row_141603 : ordinaryPi (FullData.A.row (141603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 580079) := ⟨Elkies28.K28Z000.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141603 : Fin 149155) 580079
    Elkies28.K28Z000.datum155.translatedRoot Elkies28.K28Z000.datum156.translatedRoot Elkies28.K28Z000.datum157.translatedRoot
    Elkies28.K28Z000.datum155.exponent Elkies28.K28Z000.datum156.exponent Elkies28.K28Z000.datum157.exponent
    Elkies28.K28Z000.datum155.root Elkies28.K28Z000.datum156.root Elkies28.K28Z000.datum157.root
    47572 47573 47574
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum155 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum155 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum156 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum156 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum157 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum157 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum157 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47574, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141603) =
      [(47572, 2), (47573, 2), (47574, 2)])

/-- Fully split scalar CSR row 141604, above 580163. -/
theorem row_141604 : ordinaryPi (FullData.A.row (141604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 580163) := ⟨Elkies28.K28Z000.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141604 : Fin 149155) 580163
    Elkies28.K28Z000.datum159.translatedRoot Elkies28.K28Z000.datum160.translatedRoot Elkies28.K28Z000.datum161.translatedRoot
    Elkies28.K28Z000.datum159.exponent Elkies28.K28Z000.datum160.exponent Elkies28.K28Z000.datum161.exponent
    Elkies28.K28Z000.datum159.root Elkies28.K28Z000.datum160.root Elkies28.K28Z000.datum161.root
    47576 47577 47578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum159 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum159 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum159 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum160 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum160 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum161 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum161 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141604) =
      [(47576, 2), (47577, 2), (47578, 2)])

/-- Fully split scalar CSR row 141605, above 580301. -/
theorem row_141605 : ordinaryPi (FullData.A.row (141605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 580301) := ⟨Elkies28.K28Z000.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141605 : Fin 149155) 580301
    Elkies28.K28Z000.datum167.translatedRoot Elkies28.K28Z000.datum168.translatedRoot Elkies28.K28Z000.datum169.translatedRoot
    Elkies28.K28Z000.datum167.exponent Elkies28.K28Z000.datum168.exponent Elkies28.K28Z000.datum169.exponent
    Elkies28.K28Z000.datum167.root Elkies28.K28Z000.datum168.root Elkies28.K28Z000.datum169.root
    47584 47585 47586
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum167 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum167 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum167 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum168 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum168 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum168 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum169 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum169 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47586, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141605) =
      [(47584, 2), (47585, 2), (47586, 2)])

/-- Fully split scalar CSR row 141606, above 580303. -/
theorem row_141606 : ordinaryPi (FullData.A.row (141606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 580303) := ⟨Elkies28.K28Z000.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141606 : Fin 149155) 580303
    Elkies28.K28Z000.datum170.translatedRoot Elkies28.K28Z000.datum171.translatedRoot Elkies28.K28Z000.datum172.translatedRoot
    Elkies28.K28Z000.datum170.exponent Elkies28.K28Z000.datum171.exponent Elkies28.K28Z000.datum172.exponent
    Elkies28.K28Z000.datum170.root Elkies28.K28Z000.datum171.root Elkies28.K28Z000.datum172.root
    47587 47588 47589
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum170 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum170 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum171 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum171 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum171 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum172 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum172 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum172 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47589, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141606) =
      [(47587, 2), (47588, 2), (47589, 2)])

/-- Fully split scalar CSR row 141607, above 580373. -/
theorem row_141607 : ordinaryPi (FullData.A.row (141607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 580373) := ⟨Elkies28.K28Z000.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141607 : Fin 149155) 580373
    Elkies28.K28Z000.datum176.translatedRoot Elkies28.K28Z000.datum177.translatedRoot Elkies28.K28Z000.datum178.translatedRoot
    Elkies28.K28Z000.datum176.exponent Elkies28.K28Z000.datum177.exponent Elkies28.K28Z000.datum178.exponent
    Elkies28.K28Z000.datum176.root Elkies28.K28Z000.datum177.root Elkies28.K28Z000.datum178.root
    47593 47594 47595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum176 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum176 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum176 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum177 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum177 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum177 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum178 ∈ Elkies28.K28C237.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum178 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141607) =
      [(47593, 2), (47594, 2), (47595, 2)])

/-- Fully split scalar CSR row 141608, above 580513. -/
theorem row_141608 : ordinaryPi (FullData.A.row (141608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 580513) := ⟨Elkies28.K28Z000.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141608 : Fin 149155) 580513
    Elkies28.K28Z000.datum183.translatedRoot Elkies28.K28Z000.datum184.translatedRoot Elkies28.K28Z000.datum185.translatedRoot
    Elkies28.K28Z000.datum183.exponent Elkies28.K28Z000.datum184.exponent Elkies28.K28Z000.datum185.exponent
    Elkies28.K28Z000.datum183.root Elkies28.K28Z000.datum184.root Elkies28.K28Z000.datum185.root
    47600 47601 47602
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum183 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum183 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum183 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum184 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum184 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum184 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum185 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum185 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum185 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47602, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141608) =
      [(47600, 2), (47601, 2), (47602, 2)])

/-- Fully split scalar CSR row 141609, above 580607. -/
theorem row_141609 : ordinaryPi (FullData.A.row (141609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 580607) := ⟨Elkies28.K28Z000.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141609 : Fin 149155) 580607
    Elkies28.K28Z000.datum188.translatedRoot Elkies28.K28Z000.datum189.translatedRoot Elkies28.K28Z000.datum190.translatedRoot
    Elkies28.K28Z000.datum188.exponent Elkies28.K28Z000.datum189.exponent Elkies28.K28Z000.datum190.exponent
    Elkies28.K28Z000.datum188.root Elkies28.K28Z000.datum189.root Elkies28.K28Z000.datum190.root
    47605 47606 47607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum188 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum188 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum188 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum189 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum189 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum190 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum190 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141609) =
      [(47605, 2), (47606, 2), (47607, 2)])

/-- Fully split scalar CSR row 141610, above 580673. -/
theorem row_141610 : ordinaryPi (FullData.A.row (141610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 580673) := ⟨Elkies28.K28Z000.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141610 : Fin 149155) 580673
    Elkies28.K28Z000.datum196.translatedRoot Elkies28.K28Z000.datum197.translatedRoot Elkies28.K28Z000.datum198.translatedRoot
    Elkies28.K28Z000.datum196.exponent Elkies28.K28Z000.datum197.exponent Elkies28.K28Z000.datum198.exponent
    Elkies28.K28Z000.datum196.root Elkies28.K28Z000.datum197.root Elkies28.K28Z000.datum198.root
    47613 47614 47615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum196 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum196 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum197 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum197 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum197 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum198 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum198 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum198 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141610) =
      [(47613, 2), (47614, 2), (47615, 2)])

/-- Fully split scalar CSR row 141611, above 580813. -/
theorem row_141611 : ordinaryPi (FullData.A.row (141611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 580813) := ⟨Elkies28.K28Z000.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141611 : Fin 149155) 580813
    Elkies28.K28Z000.datum205.translatedRoot Elkies28.K28Z000.datum206.translatedRoot Elkies28.K28Z000.datum207.translatedRoot
    Elkies28.K28Z000.datum205.exponent Elkies28.K28Z000.datum206.exponent Elkies28.K28Z000.datum207.exponent
    Elkies28.K28Z000.datum205.root Elkies28.K28Z000.datum206.root Elkies28.K28Z000.datum207.root
    47622 47623 47624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum205 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum205 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum206 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum206 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum207 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum207 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141611) =
      [(47622, 2), (47623, 2), (47624, 2)])

/-- Fully split scalar CSR row 141612, above 580891. -/
theorem row_141612 : ordinaryPi (FullData.A.row (141612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 580891) := ⟨Elkies28.K28Z000.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141612 : Fin 149155) 580891
    Elkies28.K28Z000.datum210.translatedRoot Elkies28.K28Z000.datum211.translatedRoot Elkies28.K28Z000.datum212.translatedRoot
    Elkies28.K28Z000.datum210.exponent Elkies28.K28Z000.datum211.exponent Elkies28.K28Z000.datum212.exponent
    Elkies28.K28Z000.datum210.root Elkies28.K28Z000.datum211.root Elkies28.K28Z000.datum212.root
    47627 47628 47629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum210 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum210 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum211 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum211 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum212 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum212 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum212 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141612) =
      [(47627, 2), (47628, 2), (47629, 2)])

/-- Fully split scalar CSR row 141613, above 581069. -/
theorem row_141613 : ordinaryPi (FullData.A.row (141613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 581069) := ⟨Elkies28.K28Z000.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141613 : Fin 149155) 581069
    Elkies28.K28Z000.datum221.translatedRoot Elkies28.K28Z000.datum222.translatedRoot Elkies28.K28Z000.datum223.translatedRoot
    Elkies28.K28Z000.datum221.exponent Elkies28.K28Z000.datum222.exponent Elkies28.K28Z000.datum223.exponent
    Elkies28.K28Z000.datum221.root Elkies28.K28Z000.datum222.root Elkies28.K28Z000.datum223.root
    47638 47639 47640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum221 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum221 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum221 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum222 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum222 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum222 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum223 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum223 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum223 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141613) =
      [(47638, 2), (47639, 2), (47640, 2)])

/-- Fully split scalar CSR row 141614, above 581071. -/
theorem row_141614 : ordinaryPi (FullData.A.row (141614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 581071) := ⟨Elkies28.K28Z000.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141614 : Fin 149155) 581071
    Elkies28.K28Z000.datum224.translatedRoot Elkies28.K28Z000.datum225.translatedRoot Elkies28.K28Z000.datum226.translatedRoot
    Elkies28.K28Z000.datum224.exponent Elkies28.K28Z000.datum225.exponent Elkies28.K28Z000.datum226.exponent
    Elkies28.K28Z000.datum224.root Elkies28.K28Z000.datum225.root Elkies28.K28Z000.datum226.root
    47641 47642 47643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum224 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum224 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum225 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum225 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum226 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum226 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141614) =
      [(47641, 2), (47642, 2), (47643, 2)])

/-- Fully split scalar CSR row 141615, above 581143. -/
theorem row_141615 : ordinaryPi (FullData.A.row (141615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 581143) := ⟨Elkies28.K28Z000.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141615 : Fin 149155) 581143
    Elkies28.K28Z000.datum230.translatedRoot Elkies28.K28Z000.datum231.translatedRoot Elkies28.K28Z000.datum232.translatedRoot
    Elkies28.K28Z000.datum230.exponent Elkies28.K28Z000.datum231.exponent Elkies28.K28Z000.datum232.exponent
    Elkies28.K28Z000.datum230.root Elkies28.K28Z000.datum231.root Elkies28.K28Z000.datum232.root
    47647 47648 47649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum230 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum230 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum230 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum231 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum231 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum231 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum232 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum232 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum232 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141615) =
      [(47647, 2), (47648, 2), (47649, 2)])

/-- Fully split scalar CSR row 141616, above 581197. -/
theorem row_141616 : ordinaryPi (FullData.A.row (141616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 581197) := ⟨Elkies28.K28Z000.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141616 : Fin 149155) 581197
    Elkies28.K28Z000.datum237.translatedRoot Elkies28.K28Z000.datum238.translatedRoot Elkies28.K28Z000.datum239.translatedRoot
    Elkies28.K28Z000.datum237.exponent Elkies28.K28Z000.datum238.exponent Elkies28.K28Z000.datum239.exponent
    Elkies28.K28Z000.datum237.root Elkies28.K28Z000.datum238.root Elkies28.K28Z000.datum239.root
    47654 47655 47656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum237 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum237 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum238 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum238 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum239 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum239 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141616) =
      [(47654, 2), (47655, 2), (47656, 2)])

/-- Fully split scalar CSR row 141617, above 581237. -/
theorem row_141617 : ordinaryPi (FullData.A.row (141617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 581237) := ⟨Elkies28.K28Z000.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141617 : Fin 149155) 581237
    Elkies28.K28Z000.datum241.translatedRoot Elkies28.K28Z000.datum242.translatedRoot Elkies28.K28Z000.datum243.translatedRoot
    Elkies28.K28Z000.datum241.exponent Elkies28.K28Z000.datum242.exponent Elkies28.K28Z000.datum243.exponent
    Elkies28.K28Z000.datum241.root Elkies28.K28Z000.datum242.root Elkies28.K28Z000.datum243.root
    47658 47659 47660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum241 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum241 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum241 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum242 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum242 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum242 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum243 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum243 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141617) =
      [(47658, 2), (47659, 2), (47660, 2)])

/-- Fully split scalar CSR row 141618, above 581411. -/
theorem row_141618 : ordinaryPi (FullData.A.row (141618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 581411) := ⟨Elkies28.K28Z000.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141618 : Fin 149155) 581411
    Elkies28.K28Z000.datum253.translatedRoot Elkies28.K28Z000.datum254.translatedRoot Elkies28.K28Z000.datum255.translatedRoot
    Elkies28.K28Z000.datum253.exponent Elkies28.K28Z000.datum254.exponent Elkies28.K28Z000.datum255.exponent
    Elkies28.K28Z000.datum253.root Elkies28.K28Z000.datum254.root Elkies28.K28Z000.datum255.root
    47670 47671 47672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum253 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum253 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum253 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum254 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum254 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum255 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum255 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141618) =
      [(47670, 2), (47671, 2), (47672, 2)])

/-- Fully split scalar CSR row 141619, above 581443. -/
theorem row_141619 : ordinaryPi (FullData.A.row (141619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 581443) := ⟨Elkies28.K28Z000.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141619 : Fin 149155) 581443
    Elkies28.K28Z000.datum257.translatedRoot Elkies28.K28Z000.datum258.translatedRoot Elkies28.K28Z000.datum259.translatedRoot
    Elkies28.K28Z000.datum257.exponent Elkies28.K28Z000.datum258.exponent Elkies28.K28Z000.datum259.exponent
    Elkies28.K28Z000.datum257.root Elkies28.K28Z000.datum258.root Elkies28.K28Z000.datum259.root
    47674 47675 47676
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum257 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum257 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum258 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum258 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum259 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum259 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum259 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47676, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141619) =
      [(47674, 2), (47675, 2), (47676, 2)])

/-- Fully split scalar CSR row 141620, above 581753. -/
theorem row_141620 : ordinaryPi (FullData.A.row (141620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 581753) := ⟨Elkies28.K28Z000.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141620 : Fin 149155) 581753
    Elkies28.K28Z000.datum276.translatedRoot Elkies28.K28Z000.datum277.translatedRoot Elkies28.K28Z000.datum278.translatedRoot
    Elkies28.K28Z000.datum276.exponent Elkies28.K28Z000.datum277.exponent Elkies28.K28Z000.datum278.exponent
    Elkies28.K28Z000.datum276.root Elkies28.K28Z000.datum277.root Elkies28.K28Z000.datum278.root
    47693 47694 47695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum276 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum276 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum277 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum277 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum277 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum278 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum278 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum278 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141620) =
      [(47693, 2), (47694, 2), (47695, 2)])

/-- Fully split scalar CSR row 141621, above 581767. -/
theorem row_141621 : ordinaryPi (FullData.A.row (141621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 581767) := ⟨Elkies28.K28Z000.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141621 : Fin 149155) 581767
    Elkies28.K28Z000.datum279.translatedRoot Elkies28.K28Z000.datum280.translatedRoot Elkies28.K28Z000.datum281.translatedRoot
    Elkies28.K28Z000.datum279.exponent Elkies28.K28Z000.datum280.exponent Elkies28.K28Z000.datum281.exponent
    Elkies28.K28Z000.datum279.root Elkies28.K28Z000.datum280.root Elkies28.K28Z000.datum281.root
    47696 47697 47698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum279 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum279 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum279 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum280 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum280 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum280 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum281 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum281 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum281 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141621) =
      [(47696, 2), (47697, 2), (47698, 2)])

/-- Fully split scalar CSR row 141622, above 581891. -/
theorem row_141622 : ordinaryPi (FullData.A.row (141622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 581891) := ⟨Elkies28.K28Z000.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141622 : Fin 149155) 581891
    Elkies28.K28Z000.datum287.translatedRoot Elkies28.K28Z000.datum288.translatedRoot Elkies28.K28Z000.datum289.translatedRoot
    Elkies28.K28Z000.datum287.exponent Elkies28.K28Z000.datum288.exponent Elkies28.K28Z000.datum289.exponent
    Elkies28.K28Z000.datum287.root Elkies28.K28Z000.datum288.root Elkies28.K28Z000.datum289.root
    47704 47705 47706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum287 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum287 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum288 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum288 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum289 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum289 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum289 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141622) =
      [(47704, 2), (47705, 2), (47706, 2)])

/-- Fully split scalar CSR row 141623, above 581909. -/
theorem row_141623 : ordinaryPi (FullData.A.row (141623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 581909) := ⟨Elkies28.K28Z000.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141623 : Fin 149155) 581909
    Elkies28.K28Z000.datum290.translatedRoot Elkies28.K28Z000.datum291.translatedRoot Elkies28.K28Z000.datum292.translatedRoot
    Elkies28.K28Z000.datum290.exponent Elkies28.K28Z000.datum291.exponent Elkies28.K28Z000.datum292.exponent
    Elkies28.K28Z000.datum290.root Elkies28.K28Z000.datum291.root Elkies28.K28Z000.datum292.root
    47707 47708 47709
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum290 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum290 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum290 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum291 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum291 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum292 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum292 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47709, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141623) =
      [(47707, 2), (47708, 2), (47709, 2)])

/-- Fully split scalar CSR row 141624, above 582031. -/
theorem row_141624 : ordinaryPi (FullData.A.row (141624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582031) := ⟨Elkies28.K28Z000.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141624 : Fin 149155) 582031
    Elkies28.K28Z000.datum298.translatedRoot Elkies28.K28Z000.datum299.translatedRoot Elkies28.K28Z000.datum300.translatedRoot
    Elkies28.K28Z000.datum298.exponent Elkies28.K28Z000.datum299.exponent Elkies28.K28Z000.datum300.exponent
    Elkies28.K28Z000.datum298.root Elkies28.K28Z000.datum299.root Elkies28.K28Z000.datum300.root
    47715 47716 47717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum298 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum298 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum298 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum299 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum299 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum300 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum300 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum300 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141624) =
      [(47715, 2), (47716, 2), (47717, 2)])

/-- Fully split scalar CSR row 141625, above 582119. -/
theorem row_141625 : ordinaryPi (FullData.A.row (141625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582119) := ⟨Elkies28.K28Z000.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141625 : Fin 149155) 582119
    Elkies28.K28Z000.datum303.translatedRoot Elkies28.K28Z000.datum304.translatedRoot Elkies28.K28Z000.datum305.translatedRoot
    Elkies28.K28Z000.datum303.exponent Elkies28.K28Z000.datum304.exponent Elkies28.K28Z000.datum305.exponent
    Elkies28.K28Z000.datum303.root Elkies28.K28Z000.datum304.root Elkies28.K28Z000.datum305.root
    47720 47721 47722
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum303 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum303 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum303 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum304 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum304 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum305 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum305 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47722, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141625) =
      [(47720, 2), (47721, 2), (47722, 2)])

/-- Fully split scalar CSR row 141626, above 582137. -/
theorem row_141626 : ordinaryPi (FullData.A.row (141626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582137) := ⟨Elkies28.K28Z000.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141626 : Fin 149155) 582137
    Elkies28.K28Z000.datum306.translatedRoot Elkies28.K28Z000.datum307.translatedRoot Elkies28.K28Z000.datum308.translatedRoot
    Elkies28.K28Z000.datum306.exponent Elkies28.K28Z000.datum307.exponent Elkies28.K28Z000.datum308.exponent
    Elkies28.K28Z000.datum306.root Elkies28.K28Z000.datum307.root Elkies28.K28Z000.datum308.root
    47723 47724 47725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum306 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum306 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum307 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum307 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum308 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum308 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141626) =
      [(47723, 2), (47724, 2), (47725, 2)])

/-- Fully split scalar CSR row 141627, above 582139. -/
theorem row_141627 : ordinaryPi (FullData.A.row (141627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582139) := ⟨Elkies28.K28Z000.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141627 : Fin 149155) 582139
    Elkies28.K28Z000.datum309.translatedRoot Elkies28.K28Z000.datum310.translatedRoot Elkies28.K28Z000.datum311.translatedRoot
    Elkies28.K28Z000.datum309.exponent Elkies28.K28Z000.datum310.exponent Elkies28.K28Z000.datum311.exponent
    Elkies28.K28Z000.datum309.root Elkies28.K28Z000.datum310.root Elkies28.K28Z000.datum311.root
    47726 47727 47728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum309 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum309 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum310 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum310 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum310 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum311 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum311 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141627) =
      [(47726, 2), (47727, 2), (47728, 2)])

/-- Fully split scalar CSR row 141628, above 582161. -/
theorem row_141628 : ordinaryPi (FullData.A.row (141628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582161) := ⟨Elkies28.K28Z000.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141628 : Fin 149155) 582161
    Elkies28.K28Z000.datum312.translatedRoot Elkies28.K28Z000.datum313.translatedRoot Elkies28.K28Z000.datum314.translatedRoot
    Elkies28.K28Z000.datum312.exponent Elkies28.K28Z000.datum313.exponent Elkies28.K28Z000.datum314.exponent
    Elkies28.K28Z000.datum312.root Elkies28.K28Z000.datum313.root Elkies28.K28Z000.datum314.root
    47729 47730 47731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum312 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum312 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum313 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum313 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum314 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum314 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum314 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141628) =
      [(47729, 2), (47730, 2), (47731, 2)])

/-- Fully split scalar CSR row 141629, above 582221. -/
theorem row_141629 : ordinaryPi (FullData.A.row (141629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582221) := ⟨Elkies28.K28Z000.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141629 : Fin 149155) 582221
    Elkies28.K28Z000.datum317.translatedRoot Elkies28.K28Z000.datum318.translatedRoot Elkies28.K28Z000.datum319.translatedRoot
    Elkies28.K28Z000.datum317.exponent Elkies28.K28Z000.datum318.exponent Elkies28.K28Z000.datum319.exponent
    Elkies28.K28Z000.datum317.root Elkies28.K28Z000.datum318.root Elkies28.K28Z000.datum319.root
    47734 47735 47736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum317 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum317 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum318 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum318 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum319 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum319 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141629) =
      [(47734, 2), (47735, 2), (47736, 2)])

/-- Fully split scalar CSR row 141630, above 582223. -/
theorem row_141630 : ordinaryPi (FullData.A.row (141630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582223) := ⟨Elkies28.K28Z000.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141630 : Fin 149155) 582223
    Elkies28.K28Z000.datum320.translatedRoot Elkies28.K28Z000.datum321.translatedRoot Elkies28.K28Z000.datum322.translatedRoot
    Elkies28.K28Z000.datum320.exponent Elkies28.K28Z000.datum321.exponent Elkies28.K28Z000.datum322.exponent
    Elkies28.K28Z000.datum320.root Elkies28.K28Z000.datum321.root Elkies28.K28Z000.datum322.root
    47737 47738 47739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum320 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum320 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum321 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum321 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum321 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum322 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum322 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum322 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141630) =
      [(47737, 2), (47738, 2), (47739, 2)])

/-- Fully split scalar CSR row 141631, above 582227. -/
theorem row_141631 : ordinaryPi (FullData.A.row (141631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582227) := ⟨Elkies28.K28Z000.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141631 : Fin 149155) 582227
    Elkies28.K28Z000.datum323.translatedRoot Elkies28.K28Z000.datum324.translatedRoot Elkies28.K28Z000.datum325.translatedRoot
    Elkies28.K28Z000.datum323.exponent Elkies28.K28Z000.datum324.exponent Elkies28.K28Z000.datum325.exponent
    Elkies28.K28Z000.datum323.root Elkies28.K28Z000.datum324.root Elkies28.K28Z000.datum325.root
    47740 47741 47742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum323 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum323 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum323 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum324 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum324 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum324 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum325 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum325 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum325 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141631) =
      [(47740, 2), (47741, 2), (47742, 2)])

/-- Fully split scalar CSR row 141632, above 582433. -/
theorem row_141632 : ordinaryPi (FullData.A.row (141632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582433) := ⟨Elkies28.K28Z000.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141632 : Fin 149155) 582433
    Elkies28.K28Z000.datum329.translatedRoot Elkies28.K28Z000.datum330.translatedRoot Elkies28.K28Z000.datum331.translatedRoot
    Elkies28.K28Z000.datum329.exponent Elkies28.K28Z000.datum330.exponent Elkies28.K28Z000.datum331.exponent
    Elkies28.K28Z000.datum329.root Elkies28.K28Z000.datum330.root Elkies28.K28Z000.datum331.root
    47746 47747 47748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum329 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum329 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum329 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum330 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum330 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum331 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum331 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141632) =
      [(47746, 2), (47747, 2), (47748, 2)])

/-- Fully split scalar CSR row 141633, above 582551. -/
theorem row_141633 : ordinaryPi (FullData.A.row (141633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582551) := ⟨Elkies28.K28Z000.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141633 : Fin 149155) 582551
    Elkies28.K28Z000.datum338.translatedRoot Elkies28.K28Z000.datum339.translatedRoot Elkies28.K28Z000.datum340.translatedRoot
    Elkies28.K28Z000.datum338.exponent Elkies28.K28Z000.datum339.exponent Elkies28.K28Z000.datum340.exponent
    Elkies28.K28Z000.datum338.root Elkies28.K28Z000.datum339.root Elkies28.K28Z000.datum340.root
    47755 47756 47757
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum338 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum338 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum338 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum339 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum339 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum339 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum340 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum340 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47757, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141633) =
      [(47755, 2), (47756, 2), (47757, 2)])

/-- Fully split scalar CSR row 141634, above 582721. -/
theorem row_141634 : ordinaryPi (FullData.A.row (141634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582721) := ⟨Elkies28.K28Z000.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141634 : Fin 149155) 582721
    Elkies28.K28Z000.datum347.translatedRoot Elkies28.K28Z000.datum348.translatedRoot Elkies28.K28Z000.datum349.translatedRoot
    Elkies28.K28Z000.datum347.exponent Elkies28.K28Z000.datum348.exponent Elkies28.K28Z000.datum349.exponent
    Elkies28.K28Z000.datum347.root Elkies28.K28Z000.datum348.root Elkies28.K28Z000.datum349.root
    47764 47765 47766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum347 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum347 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum347 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum348 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum348 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum349 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum349 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141634) =
      [(47764, 2), (47765, 2), (47766, 2)])

/-- Fully split scalar CSR row 141635, above 582727. -/
theorem row_141635 : ordinaryPi (FullData.A.row (141635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582727) := ⟨Elkies28.K28Z000.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141635 : Fin 149155) 582727
    Elkies28.K28Z000.datum350.translatedRoot Elkies28.K28Z000.datum351.translatedRoot Elkies28.K28Z000.datum352.translatedRoot
    Elkies28.K28Z000.datum350.exponent Elkies28.K28Z000.datum351.exponent Elkies28.K28Z000.datum352.exponent
    Elkies28.K28Z000.datum350.root Elkies28.K28Z000.datum351.root Elkies28.K28Z000.datum352.root
    47767 47768 47769
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum350 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum350 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum350 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum351 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum351 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum351 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum352 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum352 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum352 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47769, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141635) =
      [(47767, 2), (47768, 2), (47769, 2)])

/-- Fully split scalar CSR row 141636, above 582731. -/
theorem row_141636 : ordinaryPi (FullData.A.row (141636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582731) := ⟨Elkies28.K28Z000.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141636 : Fin 149155) 582731
    Elkies28.K28Z000.datum353.translatedRoot Elkies28.K28Z000.datum354.translatedRoot Elkies28.K28Z000.datum355.translatedRoot
    Elkies28.K28Z000.datum353.exponent Elkies28.K28Z000.datum354.exponent Elkies28.K28Z000.datum355.exponent
    Elkies28.K28Z000.datum353.root Elkies28.K28Z000.datum354.root Elkies28.K28Z000.datum355.root
    47770 47771 47772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum353 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum353 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum354 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum354 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum355 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum355 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum355 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141636) =
      [(47770, 2), (47771, 2), (47772, 2)])

/-- Fully split scalar CSR row 141637, above 582773. -/
theorem row_141637 : ordinaryPi (FullData.A.row (141637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582773) := ⟨Elkies28.K28Z000.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141637 : Fin 149155) 582773
    Elkies28.K28Z000.datum357.translatedRoot Elkies28.K28Z000.datum358.translatedRoot Elkies28.K28Z000.datum359.translatedRoot
    Elkies28.K28Z000.datum357.exponent Elkies28.K28Z000.datum358.exponent Elkies28.K28Z000.datum359.exponent
    Elkies28.K28Z000.datum357.root Elkies28.K28Z000.datum358.root Elkies28.K28Z000.datum359.root
    47774 47775 47776
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum357 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum357 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum357 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum358 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum358 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum358 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum359 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum359 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum359 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47776, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141637) =
      [(47774, 2), (47775, 2), (47776, 2)])

/-- Fully split scalar CSR row 141638, above 582949. -/
theorem row_141638 : ordinaryPi (FullData.A.row (141638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582949) := ⟨Elkies28.K28Z000.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141638 : Fin 149155) 582949
    Elkies28.K28Z000.datum366.translatedRoot Elkies28.K28Z000.datum367.translatedRoot Elkies28.K28Z000.datum368.translatedRoot
    Elkies28.K28Z000.datum366.exponent Elkies28.K28Z000.datum367.exponent Elkies28.K28Z000.datum368.exponent
    Elkies28.K28Z000.datum366.root Elkies28.K28Z000.datum367.root Elkies28.K28Z000.datum368.root
    47783 47784 47785
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum366 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum366 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum366 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum367 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum367 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum367 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum368 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum368 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47785, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141638) =
      [(47783, 2), (47784, 2), (47785, 2)])

/-- Fully split scalar CSR row 141639, above 582961. -/
theorem row_141639 : ordinaryPi (FullData.A.row (141639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582961) := ⟨Elkies28.K28Z000.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141639 : Fin 149155) 582961
    Elkies28.K28Z000.datum369.translatedRoot Elkies28.K28Z000.datum370.translatedRoot Elkies28.K28Z000.datum371.translatedRoot
    Elkies28.K28Z000.datum369.exponent Elkies28.K28Z000.datum370.exponent Elkies28.K28Z000.datum371.exponent
    Elkies28.K28Z000.datum369.root Elkies28.K28Z000.datum370.root Elkies28.K28Z000.datum371.root
    47786 47787 47788
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum369 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum369 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum370 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum370 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum371 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum371 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum371 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47788, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141639) =
      [(47786, 2), (47787, 2), (47788, 2)])

/-- Fully split scalar CSR row 141640, above 582983. -/
theorem row_141640 : ordinaryPi (FullData.A.row (141640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 582983) := ⟨Elkies28.K28Z000.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141640 : Fin 149155) 582983
    Elkies28.K28Z000.datum372.translatedRoot Elkies28.K28Z000.datum373.translatedRoot Elkies28.K28Z000.datum374.translatedRoot
    Elkies28.K28Z000.datum372.exponent Elkies28.K28Z000.datum373.exponent Elkies28.K28Z000.datum374.exponent
    Elkies28.K28Z000.datum372.root Elkies28.K28Z000.datum373.root Elkies28.K28Z000.datum374.root
    47789 47790 47791
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum372 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum372 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum372 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum373 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum373 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum373 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum374 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum374 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum374 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47791, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141640) =
      [(47789, 2), (47790, 2), (47791, 2)])

/-- Fully split scalar CSR row 141641, above 583069. -/
theorem row_141641 : ordinaryPi (FullData.A.row (141641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 583069) := ⟨Elkies28.K28Z000.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141641 : Fin 149155) 583069
    Elkies28.K28Z000.datum379.translatedRoot Elkies28.K28Z000.datum380.translatedRoot Elkies28.K28Z000.datum381.translatedRoot
    Elkies28.K28Z000.datum379.exponent Elkies28.K28Z000.datum380.exponent Elkies28.K28Z000.datum381.exponent
    Elkies28.K28Z000.datum379.root Elkies28.K28Z000.datum380.root Elkies28.K28Z000.datum381.root
    47796 47797 47798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum379 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum379 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum379 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum380 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum380 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum380 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum381 ∈ Elkies28.K28C238.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum381 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum381 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141641) =
      [(47796, 2), (47797, 2), (47798, 2)])

/-- Fully split scalar CSR row 141642, above 583153. -/
theorem row_141642 : ordinaryPi (FullData.A.row (141642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 583153) := ⟨Elkies28.K28Z000.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141642 : Fin 149155) 583153
    Elkies28.K28Z000.datum384.translatedRoot Elkies28.K28Z000.datum385.translatedRoot Elkies28.K28Z000.datum386.translatedRoot
    Elkies28.K28Z000.datum384.exponent Elkies28.K28Z000.datum385.exponent Elkies28.K28Z000.datum386.exponent
    Elkies28.K28Z000.datum384.root Elkies28.K28Z000.datum385.root Elkies28.K28Z000.datum386.root
    47801 47802 47803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum384 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum384 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum385 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum385 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum385 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum386 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum386 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum386 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141642) =
      [(47801, 2), (47802, 2), (47803, 2)])

/-- Fully split scalar CSR row 141643, above 583367. -/
theorem row_141643 : ordinaryPi (FullData.A.row (141643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 583367) := ⟨Elkies28.K28Z000.datum395.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141643 : Fin 149155) 583367
    Elkies28.K28Z000.datum395.translatedRoot Elkies28.K28Z000.datum396.translatedRoot Elkies28.K28Z000.datum397.translatedRoot
    Elkies28.K28Z000.datum395.exponent Elkies28.K28Z000.datum396.exponent Elkies28.K28Z000.datum397.exponent
    Elkies28.K28Z000.datum395.root Elkies28.K28Z000.datum396.root Elkies28.K28Z000.datum397.root
    47812 47813 47814
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum395 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum395 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum395 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum396 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum396 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum396 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum397 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum397 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum397 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47814, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141643) =
      [(47812, 2), (47813, 2), (47814, 2)])

/-- Fully split scalar CSR row 141644, above 583651. -/
theorem row_141644 : ordinaryPi (FullData.A.row (141644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 583651) := ⟨Elkies28.K28Z000.datum411.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141644 : Fin 149155) 583651
    Elkies28.K28Z000.datum411.translatedRoot Elkies28.K28Z000.datum412.translatedRoot Elkies28.K28Z000.datum413.translatedRoot
    Elkies28.K28Z000.datum411.exponent Elkies28.K28Z000.datum412.exponent Elkies28.K28Z000.datum413.exponent
    Elkies28.K28Z000.datum411.root Elkies28.K28Z000.datum412.root Elkies28.K28Z000.datum413.root
    47828 47829 47830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum411 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum411 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum411 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum412 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum412 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum412 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum413 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum413 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum413 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141644) =
      [(47828, 2), (47829, 2), (47830, 2)])

/-- Fully split scalar CSR row 141645, above 583669. -/
theorem row_141645 : ordinaryPi (FullData.A.row (141645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 583669) := ⟨Elkies28.K28Z000.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141645 : Fin 149155) 583669
    Elkies28.K28Z000.datum415.translatedRoot Elkies28.K28Z000.datum416.translatedRoot Elkies28.K28Z000.datum417.translatedRoot
    Elkies28.K28Z000.datum415.exponent Elkies28.K28Z000.datum416.exponent Elkies28.K28Z000.datum417.exponent
    Elkies28.K28Z000.datum415.root Elkies28.K28Z000.datum416.root Elkies28.K28Z000.datum417.root
    47832 47833 47834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum415 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum415 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum415 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum416 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum416 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum416 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum417 ∈ Elkies28.K28C239.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum417 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum417 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z000.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨47834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141645) =
      [(47832, 2), (47833, 2), (47834, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
