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
/-- Fully split scalar CSR row 139346, above 406247. -/
theorem row_139346 : ordinaryPi (FullData.A.row (139346 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406247) := ⟨Elkies28.K28Q041.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139346 : Fin 149155) 406247
    Elkies28.K28Q041.datum378.translatedRoot Elkies28.K28Q041.datum379.translatedRoot Elkies28.K28Q041.datum380.translatedRoot
    Elkies28.K28Q041.datum378.exponent Elkies28.K28Q041.datum379.exponent Elkies28.K28Q041.datum380.exponent
    Elkies28.K28Q041.datum378.root Elkies28.K28Q041.datum379.root Elkies28.K28Q041.datum380.root
    34195 34196 34197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum378 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum378 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum379 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum379 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum379 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum380 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum380 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139346) =
      [(34195, 2), (34196, 2), (34197, 2)])

/-- Fully split scalar CSR row 139347, above 406253. -/
theorem row_139347 : ordinaryPi (FullData.A.row (139347 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406253) := ⟨Elkies28.K28Q041.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139347 : Fin 149155) 406253
    Elkies28.K28Q041.datum381.translatedRoot Elkies28.K28Q041.datum382.translatedRoot Elkies28.K28Q041.datum383.translatedRoot
    Elkies28.K28Q041.datum381.exponent Elkies28.K28Q041.datum382.exponent Elkies28.K28Q041.datum383.exponent
    Elkies28.K28Q041.datum381.root Elkies28.K28Q041.datum382.root Elkies28.K28Q041.datum383.root
    34198 34199 34200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum381 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum381 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum382 ∈ Elkies28.K28C170.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum382 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum383 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum383 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139347) =
      [(34198, 2), (34199, 2), (34200, 2)])

/-- Fully split scalar CSR row 139348, above 406271. -/
theorem row_139348 : ordinaryPi (FullData.A.row (139348 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406271) := ⟨Elkies28.K28Q041.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139348 : Fin 149155) 406271
    Elkies28.K28Q041.datum384.translatedRoot Elkies28.K28Q041.datum385.translatedRoot Elkies28.K28Q041.datum386.translatedRoot
    Elkies28.K28Q041.datum384.exponent Elkies28.K28Q041.datum385.exponent Elkies28.K28Q041.datum386.exponent
    Elkies28.K28Q041.datum384.root Elkies28.K28Q041.datum385.root Elkies28.K28Q041.datum386.root
    34201 34202 34203
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum384 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum384 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum384 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum385 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum385 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum386 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum386 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34203, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139348) =
      [(34201, 2), (34202, 2), (34203, 2)])

/-- Fully split scalar CSR row 139349, above 406403. -/
theorem row_139349 : ordinaryPi (FullData.A.row (139349 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406403) := ⟨Elkies28.K28Q041.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139349 : Fin 149155) 406403
    Elkies28.K28Q041.datum393.translatedRoot Elkies28.K28Q041.datum394.translatedRoot Elkies28.K28Q041.datum395.translatedRoot
    Elkies28.K28Q041.datum393.exponent Elkies28.K28Q041.datum394.exponent Elkies28.K28Q041.datum395.exponent
    Elkies28.K28Q041.datum393.root Elkies28.K28Q041.datum394.root Elkies28.K28Q041.datum395.root
    34210 34211 34212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum393 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum393 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum393 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum394 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum394 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum394 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum395 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum395 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum395 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139349) =
      [(34210, 2), (34211, 2), (34212, 2)])

/-- Fully split scalar CSR row 139350, above 406579. -/
theorem row_139350 : ordinaryPi (FullData.A.row (139350 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406579) := ⟨Elkies28.K28Q042.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139350 : Fin 149155) 406579
    Elkies28.K28Q042.datum006.translatedRoot Elkies28.K28Q042.datum007.translatedRoot Elkies28.K28Q042.datum008.translatedRoot
    Elkies28.K28Q042.datum006.exponent Elkies28.K28Q042.datum007.exponent Elkies28.K28Q042.datum008.exponent
    Elkies28.K28Q042.datum006.root Elkies28.K28Q042.datum007.root Elkies28.K28Q042.datum008.root
    34223 34224 34225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum006 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum006 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum007 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum007 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum008 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum008 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139350) =
      [(34223, 2), (34224, 2), (34225, 2)])

/-- Fully split scalar CSR row 139351, above 406649. -/
theorem row_139351 : ordinaryPi (FullData.A.row (139351 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406649) := ⟨Elkies28.K28Q042.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139351 : Fin 149155) 406649
    Elkies28.K28Q042.datum011.translatedRoot Elkies28.K28Q042.datum012.translatedRoot Elkies28.K28Q042.datum013.translatedRoot
    Elkies28.K28Q042.datum011.exponent Elkies28.K28Q042.datum012.exponent Elkies28.K28Q042.datum013.exponent
    Elkies28.K28Q042.datum011.root Elkies28.K28Q042.datum012.root Elkies28.K28Q042.datum013.root
    34228 34229 34230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum011 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum011 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum012 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum012 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum013 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum013 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139351) =
      [(34228, 2), (34229, 2), (34230, 2)])

/-- Fully split scalar CSR row 139352, above 406699. -/
theorem row_139352 : ordinaryPi (FullData.A.row (139352 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406699) := ⟨Elkies28.K28Q042.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139352 : Fin 149155) 406699
    Elkies28.K28Q042.datum015.translatedRoot Elkies28.K28Q042.datum016.translatedRoot Elkies28.K28Q042.datum017.translatedRoot
    Elkies28.K28Q042.datum015.exponent Elkies28.K28Q042.datum016.exponent Elkies28.K28Q042.datum017.exponent
    Elkies28.K28Q042.datum015.root Elkies28.K28Q042.datum016.root Elkies28.K28Q042.datum017.root
    34232 34233 34234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum015 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum015 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum016 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum016 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum017 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum017 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum017 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139352) =
      [(34232, 2), (34233, 2), (34234, 2)])

/-- Fully split scalar CSR row 139353, above 406729. -/
theorem row_139353 : ordinaryPi (FullData.A.row (139353 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406729) := ⟨Elkies28.K28Q042.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139353 : Fin 149155) 406729
    Elkies28.K28Q042.datum019.translatedRoot Elkies28.K28Q042.datum020.translatedRoot Elkies28.K28Q042.datum021.translatedRoot
    Elkies28.K28Q042.datum019.exponent Elkies28.K28Q042.datum020.exponent Elkies28.K28Q042.datum021.exponent
    Elkies28.K28Q042.datum019.root Elkies28.K28Q042.datum020.root Elkies28.K28Q042.datum021.root
    34236 34237 34238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum019 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum019 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum020 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum020 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum021 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum021 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139353) =
      [(34236, 2), (34237, 2), (34238, 2)])

/-- Fully split scalar CSR row 139354, above 406811. -/
theorem row_139354 : ordinaryPi (FullData.A.row (139354 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406811) := ⟨Elkies28.K28Q042.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139354 : Fin 149155) 406811
    Elkies28.K28Q042.datum023.translatedRoot Elkies28.K28Q042.datum024.translatedRoot Elkies28.K28Q042.datum025.translatedRoot
    Elkies28.K28Q042.datum023.exponent Elkies28.K28Q042.datum024.exponent Elkies28.K28Q042.datum025.exponent
    Elkies28.K28Q042.datum023.root Elkies28.K28Q042.datum024.root Elkies28.K28Q042.datum025.root
    34240 34241 34242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum023 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum023 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum024 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum024 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum025 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum025 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139354) =
      [(34240, 2), (34241, 2), (34242, 2)])

/-- Fully split scalar CSR row 139355, above 406907. -/
theorem row_139355 : ordinaryPi (FullData.A.row (139355 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 406907) := ⟨Elkies28.K28Q042.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139355 : Fin 149155) 406907
    Elkies28.K28Q042.datum030.translatedRoot Elkies28.K28Q042.datum031.translatedRoot Elkies28.K28Q042.datum032.translatedRoot
    Elkies28.K28Q042.datum030.exponent Elkies28.K28Q042.datum031.exponent Elkies28.K28Q042.datum032.exponent
    Elkies28.K28Q042.datum030.root Elkies28.K28Q042.datum031.root Elkies28.K28Q042.datum032.root
    34247 34248 34249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum030 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum030 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum030 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum031 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum031 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum032 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum032 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum032 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139355) =
      [(34247, 2), (34248, 2), (34249, 2)])

/-- Fully split scalar CSR row 139356, above 407047. -/
theorem row_139356 : ordinaryPi (FullData.A.row (139356 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407047) := ⟨Elkies28.K28Q042.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139356 : Fin 149155) 407047
    Elkies28.K28Q042.datum036.translatedRoot Elkies28.K28Q042.datum037.translatedRoot Elkies28.K28Q042.datum038.translatedRoot
    Elkies28.K28Q042.datum036.exponent Elkies28.K28Q042.datum037.exponent Elkies28.K28Q042.datum038.exponent
    Elkies28.K28Q042.datum036.root Elkies28.K28Q042.datum037.root Elkies28.K28Q042.datum038.root
    34253 34254 34255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum036 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum036 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum037 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum037 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum038 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum038 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139356) =
      [(34253, 2), (34254, 2), (34255, 2)])

/-- Fully split scalar CSR row 139357, above 407153. -/
theorem row_139357 : ordinaryPi (FullData.A.row (139357 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407153) := ⟨Elkies28.K28Q042.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139357 : Fin 149155) 407153
    Elkies28.K28Q042.datum043.translatedRoot Elkies28.K28Q042.datum044.translatedRoot Elkies28.K28Q042.datum045.translatedRoot
    Elkies28.K28Q042.datum043.exponent Elkies28.K28Q042.datum044.exponent Elkies28.K28Q042.datum045.exponent
    Elkies28.K28Q042.datum043.root Elkies28.K28Q042.datum044.root Elkies28.K28Q042.datum045.root
    34260 34261 34262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum043 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum043 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum044 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum044 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum045 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum045 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum045 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139357) =
      [(34260, 2), (34261, 2), (34262, 2)])

/-- Fully split scalar CSR row 139358, above 407207. -/
theorem row_139358 : ordinaryPi (FullData.A.row (139358 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407207) := ⟨Elkies28.K28Q042.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139358 : Fin 149155) 407207
    Elkies28.K28Q042.datum050.translatedRoot Elkies28.K28Q042.datum051.translatedRoot Elkies28.K28Q042.datum052.translatedRoot
    Elkies28.K28Q042.datum050.exponent Elkies28.K28Q042.datum051.exponent Elkies28.K28Q042.datum052.exponent
    Elkies28.K28Q042.datum050.root Elkies28.K28Q042.datum051.root Elkies28.K28Q042.datum052.root
    34267 34268 34269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum050 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum050 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum051 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum051 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum052 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum052 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139358) =
      [(34267, 2), (34268, 2), (34269, 2)])

/-- Fully split scalar CSR row 139359, above 407273. -/
theorem row_139359 : ordinaryPi (FullData.A.row (139359 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407273) := ⟨Elkies28.K28Q042.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139359 : Fin 149155) 407273
    Elkies28.K28Q042.datum059.translatedRoot Elkies28.K28Q042.datum060.translatedRoot Elkies28.K28Q042.datum061.translatedRoot
    Elkies28.K28Q042.datum059.exponent Elkies28.K28Q042.datum060.exponent Elkies28.K28Q042.datum061.exponent
    Elkies28.K28Q042.datum059.root Elkies28.K28Q042.datum060.root Elkies28.K28Q042.datum061.root
    34276 34277 34278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum059 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum059 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum060 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum060 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum060 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum061 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum061 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139359) =
      [(34276, 2), (34277, 2), (34278, 2)])

/-- Fully split scalar CSR row 139360, above 407287. -/
theorem row_139360 : ordinaryPi (FullData.A.row (139360 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407287) := ⟨Elkies28.K28Q042.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139360 : Fin 149155) 407287
    Elkies28.K28Q042.datum062.translatedRoot Elkies28.K28Q042.datum063.translatedRoot Elkies28.K28Q042.datum064.translatedRoot
    Elkies28.K28Q042.datum062.exponent Elkies28.K28Q042.datum063.exponent Elkies28.K28Q042.datum064.exponent
    Elkies28.K28Q042.datum062.root Elkies28.K28Q042.datum063.root Elkies28.K28Q042.datum064.root
    34279 34280 34281
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum062 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum062 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum063 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum063 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum064 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum064 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34281, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139360) =
      [(34279, 2), (34280, 2), (34281, 2)])

/-- Fully split scalar CSR row 139361, above 407291. -/
theorem row_139361 : ordinaryPi (FullData.A.row (139361 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407291) := ⟨Elkies28.K28Q042.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139361 : Fin 149155) 407291
    Elkies28.K28Q042.datum065.translatedRoot Elkies28.K28Q042.datum066.translatedRoot Elkies28.K28Q042.datum067.translatedRoot
    Elkies28.K28Q042.datum065.exponent Elkies28.K28Q042.datum066.exponent Elkies28.K28Q042.datum067.exponent
    Elkies28.K28Q042.datum065.root Elkies28.K28Q042.datum066.root Elkies28.K28Q042.datum067.root
    34282 34283 34284
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum065 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum065 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum066 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum066 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum067 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum067 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum067 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34284, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139361) =
      [(34282, 2), (34283, 2), (34284, 2)])

/-- Fully split scalar CSR row 139362, above 407359. -/
theorem row_139362 : ordinaryPi (FullData.A.row (139362 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407359) := ⟨Elkies28.K28Q042.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139362 : Fin 149155) 407359
    Elkies28.K28Q042.datum071.translatedRoot Elkies28.K28Q042.datum072.translatedRoot Elkies28.K28Q042.datum073.translatedRoot
    Elkies28.K28Q042.datum071.exponent Elkies28.K28Q042.datum072.exponent Elkies28.K28Q042.datum073.exponent
    Elkies28.K28Q042.datum071.root Elkies28.K28Q042.datum072.root Elkies28.K28Q042.datum073.root
    34288 34289 34290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum071 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum071 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum071 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum072 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum072 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum072 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum073 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum073 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum073 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139362) =
      [(34288, 2), (34289, 2), (34290, 2)])

/-- Fully split scalar CSR row 139363, above 407377. -/
theorem row_139363 : ordinaryPi (FullData.A.row (139363 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407377) := ⟨Elkies28.K28Q042.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139363 : Fin 149155) 407377
    Elkies28.K28Q042.datum075.translatedRoot Elkies28.K28Q042.datum076.translatedRoot Elkies28.K28Q042.datum077.translatedRoot
    Elkies28.K28Q042.datum075.exponent Elkies28.K28Q042.datum076.exponent Elkies28.K28Q042.datum077.exponent
    Elkies28.K28Q042.datum075.root Elkies28.K28Q042.datum076.root Elkies28.K28Q042.datum077.root
    34292 34293 34294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum075 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum075 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum076 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum076 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum077 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum077 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139363) =
      [(34292, 2), (34293, 2), (34294, 2)])

/-- Fully split scalar CSR row 139364, above 407383. -/
theorem row_139364 : ordinaryPi (FullData.A.row (139364 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407383) := ⟨Elkies28.K28Q042.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139364 : Fin 149155) 407383
    Elkies28.K28Q042.datum078.translatedRoot Elkies28.K28Q042.datum079.translatedRoot Elkies28.K28Q042.datum080.translatedRoot
    Elkies28.K28Q042.datum078.exponent Elkies28.K28Q042.datum079.exponent Elkies28.K28Q042.datum080.exponent
    Elkies28.K28Q042.datum078.root Elkies28.K28Q042.datum079.root Elkies28.K28Q042.datum080.root
    34295 34296 34297
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum078 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum078 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum079 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum079 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum080 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum080 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34297, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139364) =
      [(34295, 2), (34296, 2), (34297, 2)])

/-- Fully split scalar CSR row 139365, above 407483. -/
theorem row_139365 : ordinaryPi (FullData.A.row (139365 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407483) := ⟨Elkies28.K28Q042.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139365 : Fin 149155) 407483
    Elkies28.K28Q042.datum083.translatedRoot Elkies28.K28Q042.datum084.translatedRoot Elkies28.K28Q042.datum085.translatedRoot
    Elkies28.K28Q042.datum083.exponent Elkies28.K28Q042.datum084.exponent Elkies28.K28Q042.datum085.exponent
    Elkies28.K28Q042.datum083.root Elkies28.K28Q042.datum084.root Elkies28.K28Q042.datum085.root
    34300 34301 34302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum083 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum083 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum084 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum084 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum085 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum085 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139365) =
      [(34300, 2), (34301, 2), (34302, 2)])

/-- Fully split scalar CSR row 139366, above 407567. -/
theorem row_139366 : ordinaryPi (FullData.A.row (139366 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407567) := ⟨Elkies28.K28Q042.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139366 : Fin 149155) 407567
    Elkies28.K28Q042.datum089.translatedRoot Elkies28.K28Q042.datum090.translatedRoot Elkies28.K28Q042.datum091.translatedRoot
    Elkies28.K28Q042.datum089.exponent Elkies28.K28Q042.datum090.exponent Elkies28.K28Q042.datum091.exponent
    Elkies28.K28Q042.datum089.root Elkies28.K28Q042.datum090.root Elkies28.K28Q042.datum091.root
    34306 34307 34308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum089 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum089 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum090 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum090 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum091 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum091 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139366) =
      [(34306, 2), (34307, 2), (34308, 2)])

/-- Fully split scalar CSR row 139367, above 407573. -/
theorem row_139367 : ordinaryPi (FullData.A.row (139367 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407573) := ⟨Elkies28.K28Q042.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139367 : Fin 149155) 407573
    Elkies28.K28Q042.datum092.translatedRoot Elkies28.K28Q042.datum093.translatedRoot Elkies28.K28Q042.datum094.translatedRoot
    Elkies28.K28Q042.datum092.exponent Elkies28.K28Q042.datum093.exponent Elkies28.K28Q042.datum094.exponent
    Elkies28.K28Q042.datum092.root Elkies28.K28Q042.datum093.root Elkies28.K28Q042.datum094.root
    34309 34310 34311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum092 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum092 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum092 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum093 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum093 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum094 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum094 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139367) =
      [(34309, 2), (34310, 2), (34311, 2)])

/-- Fully split scalar CSR row 139368, above 407587. -/
theorem row_139368 : ordinaryPi (FullData.A.row (139368 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407587) := ⟨Elkies28.K28Q042.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139368 : Fin 149155) 407587
    Elkies28.K28Q042.datum096.translatedRoot Elkies28.K28Q042.datum097.translatedRoot Elkies28.K28Q042.datum098.translatedRoot
    Elkies28.K28Q042.datum096.exponent Elkies28.K28Q042.datum097.exponent Elkies28.K28Q042.datum098.exponent
    Elkies28.K28Q042.datum096.root Elkies28.K28Q042.datum097.root Elkies28.K28Q042.datum098.root
    34313 34314 34315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum096 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum096 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum097 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum097 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum098 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum098 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum098 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139368) =
      [(34313, 2), (34314, 2), (34315, 2)])

/-- Fully split scalar CSR row 139369, above 407599. -/
theorem row_139369 : ordinaryPi (FullData.A.row (139369 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407599) := ⟨Elkies28.K28Q042.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139369 : Fin 149155) 407599
    Elkies28.K28Q042.datum099.translatedRoot Elkies28.K28Q042.datum100.translatedRoot Elkies28.K28Q042.datum101.translatedRoot
    Elkies28.K28Q042.datum099.exponent Elkies28.K28Q042.datum100.exponent Elkies28.K28Q042.datum101.exponent
    Elkies28.K28Q042.datum099.root Elkies28.K28Q042.datum100.root Elkies28.K28Q042.datum101.root
    34316 34317 34318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum099 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum099 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum100 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum100 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum100 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum101 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum101 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139369) =
      [(34316, 2), (34317, 2), (34318, 2)])

/-- Fully split scalar CSR row 139370, above 407651. -/
theorem row_139370 : ordinaryPi (FullData.A.row (139370 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407651) := ⟨Elkies28.K28Q042.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139370 : Fin 149155) 407651
    Elkies28.K28Q042.datum104.translatedRoot Elkies28.K28Q042.datum105.translatedRoot Elkies28.K28Q042.datum106.translatedRoot
    Elkies28.K28Q042.datum104.exponent Elkies28.K28Q042.datum105.exponent Elkies28.K28Q042.datum106.exponent
    Elkies28.K28Q042.datum104.root Elkies28.K28Q042.datum105.root Elkies28.K28Q042.datum106.root
    34321 34322 34323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum104 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum104 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum104 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum105 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum105 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum105 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum106 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum106 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum106 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139370) =
      [(34321, 2), (34322, 2), (34323, 2)])

/-- Fully split scalar CSR row 139371, above 407699. -/
theorem row_139371 : ordinaryPi (FullData.A.row (139371 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407699) := ⟨Elkies28.K28Q042.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139371 : Fin 149155) 407699
    Elkies28.K28Q042.datum109.translatedRoot Elkies28.K28Q042.datum110.translatedRoot Elkies28.K28Q042.datum111.translatedRoot
    Elkies28.K28Q042.datum109.exponent Elkies28.K28Q042.datum110.exponent Elkies28.K28Q042.datum111.exponent
    Elkies28.K28Q042.datum109.root Elkies28.K28Q042.datum110.root Elkies28.K28Q042.datum111.root
    34326 34327 34328
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum109 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum109 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum109 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum110 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum110 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum111 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum111 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34328, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139371) =
      [(34326, 2), (34327, 2), (34328, 2)])

/-- Fully split scalar CSR row 139372, above 407707. -/
theorem row_139372 : ordinaryPi (FullData.A.row (139372 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 407707) := ⟨Elkies28.K28Q042.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139372 : Fin 149155) 407707
    Elkies28.K28Q042.datum112.translatedRoot Elkies28.K28Q042.datum113.translatedRoot Elkies28.K28Q042.datum114.translatedRoot
    Elkies28.K28Q042.datum112.exponent Elkies28.K28Q042.datum113.exponent Elkies28.K28Q042.datum114.exponent
    Elkies28.K28Q042.datum112.root Elkies28.K28Q042.datum113.root Elkies28.K28Q042.datum114.root
    34329 34330 34331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum112 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum112 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum112 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum113 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum113 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum113 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum114 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum114 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139372) =
      [(34329, 2), (34330, 2), (34331, 2)])

/-- Fully split scalar CSR row 139373, above 408071. -/
theorem row_139373 : ordinaryPi (FullData.A.row (139373 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408071) := ⟨Elkies28.K28Q042.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139373 : Fin 149155) 408071
    Elkies28.K28Q042.datum136.translatedRoot Elkies28.K28Q042.datum137.translatedRoot Elkies28.K28Q042.datum138.translatedRoot
    Elkies28.K28Q042.datum136.exponent Elkies28.K28Q042.datum137.exponent Elkies28.K28Q042.datum138.exponent
    Elkies28.K28Q042.datum136.root Elkies28.K28Q042.datum137.root Elkies28.K28Q042.datum138.root
    34353 34354 34355
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum136 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum136 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum137 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum137 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum138 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum138 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34355, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139373) =
      [(34353, 2), (34354, 2), (34355, 2)])

/-- Fully split scalar CSR row 139374, above 408169. -/
theorem row_139374 : ordinaryPi (FullData.A.row (139374 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408169) := ⟨Elkies28.K28Q042.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139374 : Fin 149155) 408169
    Elkies28.K28Q042.datum141.translatedRoot Elkies28.K28Q042.datum142.translatedRoot Elkies28.K28Q042.datum143.translatedRoot
    Elkies28.K28Q042.datum141.exponent Elkies28.K28Q042.datum142.exponent Elkies28.K28Q042.datum143.exponent
    Elkies28.K28Q042.datum141.root Elkies28.K28Q042.datum142.root Elkies28.K28Q042.datum143.root
    34358 34359 34360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum141 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum141 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum142 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum142 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum143 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum143 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum143 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139374) =
      [(34358, 2), (34359, 2), (34360, 2)])

/-- Fully split scalar CSR row 139375, above 408203. -/
theorem row_139375 : ordinaryPi (FullData.A.row (139375 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408203) := ⟨Elkies28.K28Q042.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139375 : Fin 149155) 408203
    Elkies28.K28Q042.datum145.translatedRoot Elkies28.K28Q042.datum146.translatedRoot Elkies28.K28Q042.datum147.translatedRoot
    Elkies28.K28Q042.datum145.exponent Elkies28.K28Q042.datum146.exponent Elkies28.K28Q042.datum147.exponent
    Elkies28.K28Q042.datum145.root Elkies28.K28Q042.datum146.root Elkies28.K28Q042.datum147.root
    34362 34363 34364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum145 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum145 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum146 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum146 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum147 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum147 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139375) =
      [(34362, 2), (34363, 2), (34364, 2)])

/-- Fully split scalar CSR row 139376, above 408217. -/
theorem row_139376 : ordinaryPi (FullData.A.row (139376 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408217) := ⟨Elkies28.K28Q042.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139376 : Fin 149155) 408217
    Elkies28.K28Q042.datum149.translatedRoot Elkies28.K28Q042.datum150.translatedRoot Elkies28.K28Q042.datum151.translatedRoot
    Elkies28.K28Q042.datum149.exponent Elkies28.K28Q042.datum150.exponent Elkies28.K28Q042.datum151.exponent
    Elkies28.K28Q042.datum149.root Elkies28.K28Q042.datum150.root Elkies28.K28Q042.datum151.root
    34366 34367 34368
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum149 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum149 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum150 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum150 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum151 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum151 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum151 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34368, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139376) =
      [(34366, 2), (34367, 2), (34368, 2)])

/-- Fully split scalar CSR row 139377, above 408251. -/
theorem row_139377 : ordinaryPi (FullData.A.row (139377 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408251) := ⟨Elkies28.K28Q042.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139377 : Fin 149155) 408251
    Elkies28.K28Q042.datum153.translatedRoot Elkies28.K28Q042.datum154.translatedRoot Elkies28.K28Q042.datum155.translatedRoot
    Elkies28.K28Q042.datum153.exponent Elkies28.K28Q042.datum154.exponent Elkies28.K28Q042.datum155.exponent
    Elkies28.K28Q042.datum153.root Elkies28.K28Q042.datum154.root Elkies28.K28Q042.datum155.root
    34370 34371 34372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum153 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum153 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum153 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum154 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum154 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum155 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum155 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139377) =
      [(34370, 2), (34371, 2), (34372, 2)])

/-- Fully split scalar CSR row 139378, above 408337. -/
theorem row_139378 : ordinaryPi (FullData.A.row (139378 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408337) := ⟨Elkies28.K28Q042.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139378 : Fin 149155) 408337
    Elkies28.K28Q042.datum158.translatedRoot Elkies28.K28Q042.datum159.translatedRoot Elkies28.K28Q042.datum160.translatedRoot
    Elkies28.K28Q042.datum158.exponent Elkies28.K28Q042.datum159.exponent Elkies28.K28Q042.datum160.exponent
    Elkies28.K28Q042.datum158.root Elkies28.K28Q042.datum159.root Elkies28.K28Q042.datum160.root
    34375 34376 34377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum158 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum158 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum158 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum159 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum159 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum160 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum160 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139378) =
      [(34375, 2), (34376, 2), (34377, 2)])

/-- Fully split scalar CSR row 139379, above 408379. -/
theorem row_139379 : ordinaryPi (FullData.A.row (139379 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408379) := ⟨Elkies28.K28Q042.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139379 : Fin 149155) 408379
    Elkies28.K28Q042.datum163.translatedRoot Elkies28.K28Q042.datum164.translatedRoot Elkies28.K28Q042.datum165.translatedRoot
    Elkies28.K28Q042.datum163.exponent Elkies28.K28Q042.datum164.exponent Elkies28.K28Q042.datum165.exponent
    Elkies28.K28Q042.datum163.root Elkies28.K28Q042.datum164.root Elkies28.K28Q042.datum165.root
    34380 34381 34382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum163 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum163 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum163 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum164 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum164 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum165 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum165 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139379) =
      [(34380, 2), (34381, 2), (34382, 2)])

/-- Fully split scalar CSR row 139380, above 408389. -/
theorem row_139380 : ordinaryPi (FullData.A.row (139380 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408389) := ⟨Elkies28.K28Q042.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139380 : Fin 149155) 408389
    Elkies28.K28Q042.datum166.translatedRoot Elkies28.K28Q042.datum167.translatedRoot Elkies28.K28Q042.datum168.translatedRoot
    Elkies28.K28Q042.datum166.exponent Elkies28.K28Q042.datum167.exponent Elkies28.K28Q042.datum168.exponent
    Elkies28.K28Q042.datum166.root Elkies28.K28Q042.datum167.root Elkies28.K28Q042.datum168.root
    34383 34384 34385
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum166 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum166 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum167 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum167 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum167 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum168 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum168 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum168 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34385, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139380) =
      [(34383, 2), (34384, 2), (34385, 2)])

/-- Fully split scalar CSR row 139381, above 408437. -/
theorem row_139381 : ordinaryPi (FullData.A.row (139381 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408437) := ⟨Elkies28.K28Q042.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139381 : Fin 149155) 408437
    Elkies28.K28Q042.datum173.translatedRoot Elkies28.K28Q042.datum174.translatedRoot Elkies28.K28Q042.datum175.translatedRoot
    Elkies28.K28Q042.datum173.exponent Elkies28.K28Q042.datum174.exponent Elkies28.K28Q042.datum175.exponent
    Elkies28.K28Q042.datum173.root Elkies28.K28Q042.datum174.root Elkies28.K28Q042.datum175.root
    34390 34391 34392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum173 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum173 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum174 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum174 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum175 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum175 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139381) =
      [(34390, 2), (34391, 2), (34392, 2)])

/-- Fully split scalar CSR row 139382, above 408533. -/
theorem row_139382 : ordinaryPi (FullData.A.row (139382 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408533) := ⟨Elkies28.K28Q042.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139382 : Fin 149155) 408533
    Elkies28.K28Q042.datum178.translatedRoot Elkies28.K28Q042.datum179.translatedRoot Elkies28.K28Q042.datum180.translatedRoot
    Elkies28.K28Q042.datum178.exponent Elkies28.K28Q042.datum179.exponent Elkies28.K28Q042.datum180.exponent
    Elkies28.K28Q042.datum178.root Elkies28.K28Q042.datum179.root Elkies28.K28Q042.datum180.root
    34395 34396 34397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum178 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum178 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum179 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum179 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum180 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum180 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139382) =
      [(34395, 2), (34396, 2), (34397, 2)])

/-- Fully split scalar CSR row 139383, above 408539. -/
theorem row_139383 : ordinaryPi (FullData.A.row (139383 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408539) := ⟨Elkies28.K28Q042.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139383 : Fin 149155) 408539
    Elkies28.K28Q042.datum181.translatedRoot Elkies28.K28Q042.datum182.translatedRoot Elkies28.K28Q042.datum183.translatedRoot
    Elkies28.K28Q042.datum181.exponent Elkies28.K28Q042.datum182.exponent Elkies28.K28Q042.datum183.exponent
    Elkies28.K28Q042.datum181.root Elkies28.K28Q042.datum182.root Elkies28.K28Q042.datum183.root
    34398 34399 34400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum181 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum181 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum182 ∈ Elkies28.K28C171.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum182 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum183 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum183 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139383) =
      [(34398, 2), (34399, 2), (34400, 2)])

/-- Fully split scalar CSR row 139384, above 408659. -/
theorem row_139384 : ordinaryPi (FullData.A.row (139384 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408659) := ⟨Elkies28.K28Q042.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139384 : Fin 149155) 408659
    Elkies28.K28Q042.datum188.translatedRoot Elkies28.K28Q042.datum189.translatedRoot Elkies28.K28Q042.datum190.translatedRoot
    Elkies28.K28Q042.datum188.exponent Elkies28.K28Q042.datum189.exponent Elkies28.K28Q042.datum190.exponent
    Elkies28.K28Q042.datum188.root Elkies28.K28Q042.datum189.root Elkies28.K28Q042.datum190.root
    34405 34406 34407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum188 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum188 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum188 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum189 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum189 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum190 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum190 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139384) =
      [(34405, 2), (34406, 2), (34407, 2)])

/-- Fully split scalar CSR row 139385, above 408719. -/
theorem row_139385 : ordinaryPi (FullData.A.row (139385 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408719) := ⟨Elkies28.K28Q042.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139385 : Fin 149155) 408719
    Elkies28.K28Q042.datum194.translatedRoot Elkies28.K28Q042.datum195.translatedRoot Elkies28.K28Q042.datum196.translatedRoot
    Elkies28.K28Q042.datum194.exponent Elkies28.K28Q042.datum195.exponent Elkies28.K28Q042.datum196.exponent
    Elkies28.K28Q042.datum194.root Elkies28.K28Q042.datum195.root Elkies28.K28Q042.datum196.root
    34411 34412 34413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum194 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum194 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum195 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum195 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum196 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum196 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum196 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139385) =
      [(34411, 2), (34412, 2), (34413, 2)])

/-- Fully split scalar CSR row 139386, above 408763. -/
theorem row_139386 : ordinaryPi (FullData.A.row (139386 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408763) := ⟨Elkies28.K28Q042.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139386 : Fin 149155) 408763
    Elkies28.K28Q042.datum198.translatedRoot Elkies28.K28Q042.datum199.translatedRoot Elkies28.K28Q042.datum200.translatedRoot
    Elkies28.K28Q042.datum198.exponent Elkies28.K28Q042.datum199.exponent Elkies28.K28Q042.datum200.exponent
    Elkies28.K28Q042.datum198.root Elkies28.K28Q042.datum199.root Elkies28.K28Q042.datum200.root
    34415 34416 34417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum198 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum198 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum198 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum199 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum199 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum200 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum200 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139386) =
      [(34415, 2), (34416, 2), (34417, 2)])

/-- Fully split scalar CSR row 139387, above 408787. -/
theorem row_139387 : ordinaryPi (FullData.A.row (139387 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408787) := ⟨Elkies28.K28Q042.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139387 : Fin 149155) 408787
    Elkies28.K28Q042.datum203.translatedRoot Elkies28.K28Q042.datum204.translatedRoot Elkies28.K28Q042.datum205.translatedRoot
    Elkies28.K28Q042.datum203.exponent Elkies28.K28Q042.datum204.exponent Elkies28.K28Q042.datum205.exponent
    Elkies28.K28Q042.datum203.root Elkies28.K28Q042.datum204.root Elkies28.K28Q042.datum205.root
    34420 34421 34422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum203 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum203 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum204 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum204 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum204 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum205 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum205 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139387) =
      [(34420, 2), (34421, 2), (34422, 2)])

/-- Fully split scalar CSR row 139388, above 408923. -/
theorem row_139388 : ordinaryPi (FullData.A.row (139388 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 408923) := ⟨Elkies28.K28Q042.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139388 : Fin 149155) 408923
    Elkies28.K28Q042.datum211.translatedRoot Elkies28.K28Q042.datum212.translatedRoot Elkies28.K28Q042.datum213.translatedRoot
    Elkies28.K28Q042.datum211.exponent Elkies28.K28Q042.datum212.exponent Elkies28.K28Q042.datum213.exponent
    Elkies28.K28Q042.datum211.root Elkies28.K28Q042.datum212.root Elkies28.K28Q042.datum213.root
    34428 34429 34430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum211 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum211 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum212 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum212 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum213 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum213 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139388) =
      [(34428, 2), (34429, 2), (34430, 2)])

/-- Fully split scalar CSR row 139389, above 409187. -/
theorem row_139389 : ordinaryPi (FullData.A.row (139389 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409187) := ⟨Elkies28.K28Q042.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139389 : Fin 149155) 409187
    Elkies28.K28Q042.datum224.translatedRoot Elkies28.K28Q042.datum225.translatedRoot Elkies28.K28Q042.datum226.translatedRoot
    Elkies28.K28Q042.datum224.exponent Elkies28.K28Q042.datum225.exponent Elkies28.K28Q042.datum226.exponent
    Elkies28.K28Q042.datum224.root Elkies28.K28Q042.datum225.root Elkies28.K28Q042.datum226.root
    34441 34442 34443
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum224 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum224 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum225 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum225 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum226 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum226 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34443, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139389) =
      [(34441, 2), (34442, 2), (34443, 2)])

/-- Fully split scalar CSR row 139390, above 409217. -/
theorem row_139390 : ordinaryPi (FullData.A.row (139390 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409217) := ⟨Elkies28.K28Q042.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139390 : Fin 149155) 409217
    Elkies28.K28Q042.datum227.translatedRoot Elkies28.K28Q042.datum228.translatedRoot Elkies28.K28Q042.datum229.translatedRoot
    Elkies28.K28Q042.datum227.exponent Elkies28.K28Q042.datum228.exponent Elkies28.K28Q042.datum229.exponent
    Elkies28.K28Q042.datum227.root Elkies28.K28Q042.datum228.root Elkies28.K28Q042.datum229.root
    34444 34445 34446
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum227 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum227 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum228 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum228 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum229 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum229 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34446, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139390) =
      [(34444, 2), (34445, 2), (34446, 2)])

/-- Fully split scalar CSR row 139391, above 409261. -/
theorem row_139391 : ordinaryPi (FullData.A.row (139391 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409261) := ⟨Elkies28.K28Q042.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139391 : Fin 149155) 409261
    Elkies28.K28Q042.datum232.translatedRoot Elkies28.K28Q042.datum233.translatedRoot Elkies28.K28Q042.datum234.translatedRoot
    Elkies28.K28Q042.datum232.exponent Elkies28.K28Q042.datum233.exponent Elkies28.K28Q042.datum234.exponent
    Elkies28.K28Q042.datum232.root Elkies28.K28Q042.datum233.root Elkies28.K28Q042.datum234.root
    34449 34450 34451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum232 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum232 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum233 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum233 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum234 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum234 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139391) =
      [(34449, 2), (34450, 2), (34451, 2)])

/-- Fully split scalar CSR row 139392, above 409291. -/
theorem row_139392 : ordinaryPi (FullData.A.row (139392 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409291) := ⟨Elkies28.K28Q042.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139392 : Fin 149155) 409291
    Elkies28.K28Q042.datum237.translatedRoot Elkies28.K28Q042.datum238.translatedRoot Elkies28.K28Q042.datum239.translatedRoot
    Elkies28.K28Q042.datum237.exponent Elkies28.K28Q042.datum238.exponent Elkies28.K28Q042.datum239.exponent
    Elkies28.K28Q042.datum237.root Elkies28.K28Q042.datum238.root Elkies28.K28Q042.datum239.root
    34454 34455 34456
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum237 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum237 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum237 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum238 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum238 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum238 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum239 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum239 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum239 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34456, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139392) =
      [(34454, 2), (34455, 2), (34456, 2)])

/-- Fully split scalar CSR row 139393, above 409333. -/
theorem row_139393 : ordinaryPi (FullData.A.row (139393 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409333) := ⟨Elkies28.K28Q042.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139393 : Fin 149155) 409333
    Elkies28.K28Q042.datum240.translatedRoot Elkies28.K28Q042.datum241.translatedRoot Elkies28.K28Q042.datum242.translatedRoot
    Elkies28.K28Q042.datum240.exponent Elkies28.K28Q042.datum241.exponent Elkies28.K28Q042.datum242.exponent
    Elkies28.K28Q042.datum240.root Elkies28.K28Q042.datum241.root Elkies28.K28Q042.datum242.root
    34457 34458 34459
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum240 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum240 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum240 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum241 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum241 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum241 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum242 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum242 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34459, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139393) =
      [(34457, 2), (34458, 2), (34459, 2)])

/-- Fully split scalar CSR row 139394, above 409349. -/
theorem row_139394 : ordinaryPi (FullData.A.row (139394 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409349) := ⟨Elkies28.K28Q042.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139394 : Fin 149155) 409349
    Elkies28.K28Q042.datum244.translatedRoot Elkies28.K28Q042.datum245.translatedRoot Elkies28.K28Q042.datum246.translatedRoot
    Elkies28.K28Q042.datum244.exponent Elkies28.K28Q042.datum245.exponent Elkies28.K28Q042.datum246.exponent
    Elkies28.K28Q042.datum244.root Elkies28.K28Q042.datum245.root Elkies28.K28Q042.datum246.root
    34461 34462 34463
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum244 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum244 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum245 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum245 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum246 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum246 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34463, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139394) =
      [(34461, 2), (34462, 2), (34463, 2)])

/-- Fully split scalar CSR row 139395, above 409433. -/
theorem row_139395 : ordinaryPi (FullData.A.row (139395 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409433) := ⟨Elkies28.K28Q042.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139395 : Fin 149155) 409433
    Elkies28.K28Q042.datum251.translatedRoot Elkies28.K28Q042.datum252.translatedRoot Elkies28.K28Q042.datum253.translatedRoot
    Elkies28.K28Q042.datum251.exponent Elkies28.K28Q042.datum252.exponent Elkies28.K28Q042.datum253.exponent
    Elkies28.K28Q042.datum251.root Elkies28.K28Q042.datum252.root Elkies28.K28Q042.datum253.root
    34468 34469 34470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum251 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum251 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum252 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum252 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum253 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum253 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139395) =
      [(34468, 2), (34469, 2), (34470, 2)])

/-- Fully split scalar CSR row 139396, above 409463. -/
theorem row_139396 : ordinaryPi (FullData.A.row (139396 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409463) := ⟨Elkies28.K28Q042.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139396 : Fin 149155) 409463
    Elkies28.K28Q042.datum255.translatedRoot Elkies28.K28Q042.datum256.translatedRoot Elkies28.K28Q042.datum257.translatedRoot
    Elkies28.K28Q042.datum255.exponent Elkies28.K28Q042.datum256.exponent Elkies28.K28Q042.datum257.exponent
    Elkies28.K28Q042.datum255.root Elkies28.K28Q042.datum256.root Elkies28.K28Q042.datum257.root
    34472 34473 34474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum255 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum255 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum256 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum256 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum257 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum257 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139396) =
      [(34472, 2), (34473, 2), (34474, 2)])

/-- Fully split scalar CSR row 139397, above 409573. -/
theorem row_139397 : ordinaryPi (FullData.A.row (139397 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409573) := ⟨Elkies28.K28Q042.datum265.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139397 : Fin 149155) 409573
    Elkies28.K28Q042.datum265.translatedRoot Elkies28.K28Q042.datum266.translatedRoot Elkies28.K28Q042.datum267.translatedRoot
    Elkies28.K28Q042.datum265.exponent Elkies28.K28Q042.datum266.exponent Elkies28.K28Q042.datum267.exponent
    Elkies28.K28Q042.datum265.root Elkies28.K28Q042.datum266.root Elkies28.K28Q042.datum267.root
    34482 34483 34484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum265 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum265 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum266 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum266 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum267 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum267 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139397) =
      [(34482, 2), (34483, 2), (34484, 2)])

/-- Fully split scalar CSR row 139398, above 409579. -/
theorem row_139398 : ordinaryPi (FullData.A.row (139398 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409579) := ⟨Elkies28.K28Q042.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139398 : Fin 149155) 409579
    Elkies28.K28Q042.datum268.translatedRoot Elkies28.K28Q042.datum269.translatedRoot Elkies28.K28Q042.datum270.translatedRoot
    Elkies28.K28Q042.datum268.exponent Elkies28.K28Q042.datum269.exponent Elkies28.K28Q042.datum270.exponent
    Elkies28.K28Q042.datum268.root Elkies28.K28Q042.datum269.root Elkies28.K28Q042.datum270.root
    34485 34486 34487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum268 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum268 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum269 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum269 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum270 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum270 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum270 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139398) =
      [(34485, 2), (34486, 2), (34487, 2)])

/-- Fully split scalar CSR row 139399, above 409589. -/
theorem row_139399 : ordinaryPi (FullData.A.row (139399 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409589) := ⟨Elkies28.K28Q042.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139399 : Fin 149155) 409589
    Elkies28.K28Q042.datum271.translatedRoot Elkies28.K28Q042.datum272.translatedRoot Elkies28.K28Q042.datum273.translatedRoot
    Elkies28.K28Q042.datum271.exponent Elkies28.K28Q042.datum272.exponent Elkies28.K28Q042.datum273.exponent
    Elkies28.K28Q042.datum271.root Elkies28.K28Q042.datum272.root Elkies28.K28Q042.datum273.root
    34488 34489 34490
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum271 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum271 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum272 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum272 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum273 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum273 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34490, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139399) =
      [(34488, 2), (34489, 2), (34490, 2)])

/-- Fully split scalar CSR row 139400, above 409609. -/
theorem row_139400 : ordinaryPi (FullData.A.row (139400 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409609) := ⟨Elkies28.K28Q042.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139400 : Fin 149155) 409609
    Elkies28.K28Q042.datum274.translatedRoot Elkies28.K28Q042.datum275.translatedRoot Elkies28.K28Q042.datum276.translatedRoot
    Elkies28.K28Q042.datum274.exponent Elkies28.K28Q042.datum275.exponent Elkies28.K28Q042.datum276.exponent
    Elkies28.K28Q042.datum274.root Elkies28.K28Q042.datum275.root Elkies28.K28Q042.datum276.root
    34491 34492 34493
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum274 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum274 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum275 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum275 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum275 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum276 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum276 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum276 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34493, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139400) =
      [(34491, 2), (34492, 2), (34493, 2)])

/-- Fully split scalar CSR row 139401, above 409691. -/
theorem row_139401 : ordinaryPi (FullData.A.row (139401 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409691) := ⟨Elkies28.K28Q042.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139401 : Fin 149155) 409691
    Elkies28.K28Q042.datum279.translatedRoot Elkies28.K28Q042.datum280.translatedRoot Elkies28.K28Q042.datum281.translatedRoot
    Elkies28.K28Q042.datum279.exponent Elkies28.K28Q042.datum280.exponent Elkies28.K28Q042.datum281.exponent
    Elkies28.K28Q042.datum279.root Elkies28.K28Q042.datum280.root Elkies28.K28Q042.datum281.root
    34496 34497 34498
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum279 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum279 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum280 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum280 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum280 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum281 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum281 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34498, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139401) =
      [(34496, 2), (34497, 2), (34498, 2)])

/-- Fully split scalar CSR row 139402, above 409831. -/
theorem row_139402 : ordinaryPi (FullData.A.row (139402 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409831) := ⟨Elkies28.K28Q042.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139402 : Fin 149155) 409831
    Elkies28.K28Q042.datum286.translatedRoot Elkies28.K28Q042.datum287.translatedRoot Elkies28.K28Q042.datum288.translatedRoot
    Elkies28.K28Q042.datum286.exponent Elkies28.K28Q042.datum287.exponent Elkies28.K28Q042.datum288.exponent
    Elkies28.K28Q042.datum286.root Elkies28.K28Q042.datum287.root Elkies28.K28Q042.datum288.root
    34503 34504 34505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum286 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum286 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum287 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum287 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum287 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum288 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum288 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum288 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139402) =
      [(34503, 2), (34504, 2), (34505, 2)])

/-- Fully split scalar CSR row 139403, above 409841. -/
theorem row_139403 : ordinaryPi (FullData.A.row (139403 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409841) := ⟨Elkies28.K28Q042.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139403 : Fin 149155) 409841
    Elkies28.K28Q042.datum289.translatedRoot Elkies28.K28Q042.datum290.translatedRoot Elkies28.K28Q042.datum291.translatedRoot
    Elkies28.K28Q042.datum289.exponent Elkies28.K28Q042.datum290.exponent Elkies28.K28Q042.datum291.exponent
    Elkies28.K28Q042.datum289.root Elkies28.K28Q042.datum290.root Elkies28.K28Q042.datum291.root
    34506 34507 34508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum289 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum289 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum289 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum290 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum290 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum290 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum291 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum291 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139403) =
      [(34506, 2), (34507, 2), (34508, 2)])

/-- Fully split scalar CSR row 139404, above 409867. -/
theorem row_139404 : ordinaryPi (FullData.A.row (139404 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409867) := ⟨Elkies28.K28Q042.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139404 : Fin 149155) 409867
    Elkies28.K28Q042.datum293.translatedRoot Elkies28.K28Q042.datum294.translatedRoot Elkies28.K28Q042.datum295.translatedRoot
    Elkies28.K28Q042.datum293.exponent Elkies28.K28Q042.datum294.exponent Elkies28.K28Q042.datum295.exponent
    Elkies28.K28Q042.datum293.root Elkies28.K28Q042.datum294.root Elkies28.K28Q042.datum295.root
    34510 34511 34512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum293 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum293 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum294 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum294 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum295 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum295 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum295 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139404) =
      [(34510, 2), (34511, 2), (34512, 2)])

/-- Fully split scalar CSR row 139405, above 409889. -/
theorem row_139405 : ordinaryPi (FullData.A.row (139405 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409889) := ⟨Elkies28.K28Q042.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139405 : Fin 149155) 409889
    Elkies28.K28Q042.datum297.translatedRoot Elkies28.K28Q042.datum298.translatedRoot Elkies28.K28Q042.datum299.translatedRoot
    Elkies28.K28Q042.datum297.exponent Elkies28.K28Q042.datum298.exponent Elkies28.K28Q042.datum299.exponent
    Elkies28.K28Q042.datum297.root Elkies28.K28Q042.datum298.root Elkies28.K28Q042.datum299.root
    34514 34515 34516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum297 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum297 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum297 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum298 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum298 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum298 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum299 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum299 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum299 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139405) =
      [(34514, 2), (34515, 2), (34516, 2)])

/-- Fully split scalar CSR row 139406, above 409891. -/
theorem row_139406 : ordinaryPi (FullData.A.row (139406 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409891) := ⟨Elkies28.K28Q042.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139406 : Fin 149155) 409891
    Elkies28.K28Q042.datum300.translatedRoot Elkies28.K28Q042.datum301.translatedRoot Elkies28.K28Q042.datum302.translatedRoot
    Elkies28.K28Q042.datum300.exponent Elkies28.K28Q042.datum301.exponent Elkies28.K28Q042.datum302.exponent
    Elkies28.K28Q042.datum300.root Elkies28.K28Q042.datum301.root Elkies28.K28Q042.datum302.root
    34517 34518 34519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum300 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum300 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum300 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum301 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum301 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum302 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum302 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum302 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139406) =
      [(34517, 2), (34518, 2), (34519, 2)])

/-- Fully split scalar CSR row 139407, above 409901. -/
theorem row_139407 : ordinaryPi (FullData.A.row (139407 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409901) := ⟨Elkies28.K28Q042.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139407 : Fin 149155) 409901
    Elkies28.K28Q042.datum304.translatedRoot Elkies28.K28Q042.datum305.translatedRoot Elkies28.K28Q042.datum306.translatedRoot
    Elkies28.K28Q042.datum304.exponent Elkies28.K28Q042.datum305.exponent Elkies28.K28Q042.datum306.exponent
    Elkies28.K28Q042.datum304.root Elkies28.K28Q042.datum305.root Elkies28.K28Q042.datum306.root
    34521 34522 34523
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum304 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum304 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum305 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum305 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum306 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum306 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34523, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139407) =
      [(34521, 2), (34522, 2), (34523, 2)])

/-- Fully split scalar CSR row 139408, above 409951. -/
theorem row_139408 : ordinaryPi (FullData.A.row (139408 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 409951) := ⟨Elkies28.K28Q042.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139408 : Fin 149155) 409951
    Elkies28.K28Q042.datum310.translatedRoot Elkies28.K28Q042.datum311.translatedRoot Elkies28.K28Q042.datum312.translatedRoot
    Elkies28.K28Q042.datum310.exponent Elkies28.K28Q042.datum311.exponent Elkies28.K28Q042.datum312.exponent
    Elkies28.K28Q042.datum310.root Elkies28.K28Q042.datum311.root Elkies28.K28Q042.datum312.root
    34527 34528 34529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum310 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum310 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum311 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum311 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum311 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum312 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum312 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum312 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139408) =
      [(34527, 2), (34528, 2), (34529, 2)])

/-- Fully split scalar CSR row 139409, above 410087. -/
theorem row_139409 : ordinaryPi (FullData.A.row (139409 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 410087) := ⟨Elkies28.K28Q042.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139409 : Fin 149155) 410087
    Elkies28.K28Q042.datum318.translatedRoot Elkies28.K28Q042.datum319.translatedRoot Elkies28.K28Q042.datum320.translatedRoot
    Elkies28.K28Q042.datum318.exponent Elkies28.K28Q042.datum319.exponent Elkies28.K28Q042.datum320.exponent
    Elkies28.K28Q042.datum318.root Elkies28.K28Q042.datum319.root Elkies28.K28Q042.datum320.root
    34535 34536 34537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum318 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum318 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum319 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum319 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum320 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum320 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum320 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139409) =
      [(34535, 2), (34536, 2), (34537, 2)])

/-- Fully split scalar CSR row 139410, above 410117. -/
theorem row_139410 : ordinaryPi (FullData.A.row (139410 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 410117) := ⟨Elkies28.K28Q042.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139410 : Fin 149155) 410117
    Elkies28.K28Q042.datum322.translatedRoot Elkies28.K28Q042.datum323.translatedRoot Elkies28.K28Q042.datum324.translatedRoot
    Elkies28.K28Q042.datum322.exponent Elkies28.K28Q042.datum323.exponent Elkies28.K28Q042.datum324.exponent
    Elkies28.K28Q042.datum322.root Elkies28.K28Q042.datum323.root Elkies28.K28Q042.datum324.root
    34539 34540 34541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum322 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum322 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum323 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum323 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum324 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum324 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139410) =
      [(34539, 2), (34540, 2), (34541, 2)])

/-- Fully split scalar CSR row 139411, above 410149. -/
theorem row_139411 : ordinaryPi (FullData.A.row (139411 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 410149) := ⟨Elkies28.K28Q042.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139411 : Fin 149155) 410149
    Elkies28.K28Q042.datum328.translatedRoot Elkies28.K28Q042.datum329.translatedRoot Elkies28.K28Q042.datum330.translatedRoot
    Elkies28.K28Q042.datum328.exponent Elkies28.K28Q042.datum329.exponent Elkies28.K28Q042.datum330.exponent
    Elkies28.K28Q042.datum328.root Elkies28.K28Q042.datum329.root Elkies28.K28Q042.datum330.root
    34545 34546 34547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum328 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum328 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum329 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum329 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum330 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum330 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139411) =
      [(34545, 2), (34546, 2), (34547, 2)])

/-- Fully split scalar CSR row 139412, above 410233. -/
theorem row_139412 : ordinaryPi (FullData.A.row (139412 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 410233) := ⟨Elkies28.K28Q042.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139412 : Fin 149155) 410233
    Elkies28.K28Q042.datum331.translatedRoot Elkies28.K28Q042.datum332.translatedRoot Elkies28.K28Q042.datum333.translatedRoot
    Elkies28.K28Q042.datum331.exponent Elkies28.K28Q042.datum332.exponent Elkies28.K28Q042.datum333.exponent
    Elkies28.K28Q042.datum331.root Elkies28.K28Q042.datum332.root Elkies28.K28Q042.datum333.root
    34548 34549 34550
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum331 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum331 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum332 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum332 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum333 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum333 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34550, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139412) =
      [(34548, 2), (34549, 2), (34550, 2)])

/-- Fully split scalar CSR row 139413, above 410411. -/
theorem row_139413 : ordinaryPi (FullData.A.row (139413 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 410411) := ⟨Elkies28.K28Q042.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139413 : Fin 149155) 410411
    Elkies28.K28Q042.datum343.translatedRoot Elkies28.K28Q042.datum344.translatedRoot Elkies28.K28Q042.datum345.translatedRoot
    Elkies28.K28Q042.datum343.exponent Elkies28.K28Q042.datum344.exponent Elkies28.K28Q042.datum345.exponent
    Elkies28.K28Q042.datum343.root Elkies28.K28Q042.datum344.root Elkies28.K28Q042.datum345.root
    34560 34561 34562
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum343 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum343 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum344 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum344 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum345 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum345 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34562, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139413) =
      [(34560, 2), (34561, 2), (34562, 2)])

/-- Fully split scalar CSR row 139414, above 410453. -/
theorem row_139414 : ordinaryPi (FullData.A.row (139414 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 410453) := ⟨Elkies28.K28Q042.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139414 : Fin 149155) 410453
    Elkies28.K28Q042.datum347.translatedRoot Elkies28.K28Q042.datum348.translatedRoot Elkies28.K28Q042.datum349.translatedRoot
    Elkies28.K28Q042.datum347.exponent Elkies28.K28Q042.datum348.exponent Elkies28.K28Q042.datum349.exponent
    Elkies28.K28Q042.datum347.root Elkies28.K28Q042.datum348.root Elkies28.K28Q042.datum349.root
    34564 34565 34566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum347 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum347 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum348 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum348 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum349 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum349 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139414) =
      [(34564, 2), (34565, 2), (34566, 2)])

/-- Fully split scalar CSR row 139415, above 410491. -/
theorem row_139415 : ordinaryPi (FullData.A.row (139415 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 410491) := ⟨Elkies28.K28Q042.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139415 : Fin 149155) 410491
    Elkies28.K28Q042.datum353.translatedRoot Elkies28.K28Q042.datum354.translatedRoot Elkies28.K28Q042.datum355.translatedRoot
    Elkies28.K28Q042.datum353.exponent Elkies28.K28Q042.datum354.exponent Elkies28.K28Q042.datum355.exponent
    Elkies28.K28Q042.datum353.root Elkies28.K28Q042.datum354.root Elkies28.K28Q042.datum355.root
    34570 34571 34572
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum353 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum353 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum353 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum354 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum354 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum355 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum355 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34572, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139415) =
      [(34570, 2), (34571, 2), (34572, 2)])

/-- Fully split scalar CSR row 139416, above 410513. -/
theorem row_139416 : ordinaryPi (FullData.A.row (139416 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 410513) := ⟨Elkies28.K28Q042.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139416 : Fin 149155) 410513
    Elkies28.K28Q042.datum356.translatedRoot Elkies28.K28Q042.datum357.translatedRoot Elkies28.K28Q042.datum358.translatedRoot
    Elkies28.K28Q042.datum356.exponent Elkies28.K28Q042.datum357.exponent Elkies28.K28Q042.datum358.exponent
    Elkies28.K28Q042.datum356.root Elkies28.K28Q042.datum357.root Elkies28.K28Q042.datum358.root
    34573 34574 34575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum356 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum356 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum357 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum357 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum358 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum358 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum358 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139416) =
      [(34573, 2), (34574, 2), (34575, 2)])

/-- Fully split scalar CSR row 139417, above 410519. -/
theorem row_139417 : ordinaryPi (FullData.A.row (139417 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 410519) := ⟨Elkies28.K28Q042.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139417 : Fin 149155) 410519
    Elkies28.K28Q042.datum359.translatedRoot Elkies28.K28Q042.datum360.translatedRoot Elkies28.K28Q042.datum361.translatedRoot
    Elkies28.K28Q042.datum359.exponent Elkies28.K28Q042.datum360.exponent Elkies28.K28Q042.datum361.exponent
    Elkies28.K28Q042.datum359.root Elkies28.K28Q042.datum360.root Elkies28.K28Q042.datum361.root
    34576 34577 34578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum359 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum359 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum360 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum360 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum361 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum361 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139417) =
      [(34576, 2), (34577, 2), (34578, 2)])

/-- Fully split scalar CSR row 139418, above 410587. -/
theorem row_139418 : ordinaryPi (FullData.A.row (139418 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 410587) := ⟨Elkies28.K28Q042.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139418 : Fin 149155) 410587
    Elkies28.K28Q042.datum363.translatedRoot Elkies28.K28Q042.datum364.translatedRoot Elkies28.K28Q042.datum365.translatedRoot
    Elkies28.K28Q042.datum363.exponent Elkies28.K28Q042.datum364.exponent Elkies28.K28Q042.datum365.exponent
    Elkies28.K28Q042.datum363.root Elkies28.K28Q042.datum364.root Elkies28.K28Q042.datum365.root
    34580 34581 34582
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum363 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum363 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum364 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum364 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum364 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum365 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum365 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum365 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34582, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139418) =
      [(34580, 2), (34581, 2), (34582, 2)])

/-- Fully split scalar CSR row 139419, above 410759. -/
theorem row_139419 : ordinaryPi (FullData.A.row (139419 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 410759) := ⟨Elkies28.K28Q042.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139419 : Fin 149155) 410759
    Elkies28.K28Q042.datum374.translatedRoot Elkies28.K28Q042.datum375.translatedRoot Elkies28.K28Q042.datum376.translatedRoot
    Elkies28.K28Q042.datum374.exponent Elkies28.K28Q042.datum375.exponent Elkies28.K28Q042.datum376.exponent
    Elkies28.K28Q042.datum374.root Elkies28.K28Q042.datum375.root Elkies28.K28Q042.datum376.root
    34591 34592 34593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum374 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum374 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum374 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum375 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum375 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum376 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum376 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139419) =
      [(34591, 2), (34592, 2), (34593, 2)])

/-- Fully split scalar CSR row 139420, above 410807. -/
theorem row_139420 : ordinaryPi (FullData.A.row (139420 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 410807) := ⟨Elkies28.K28Q042.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139420 : Fin 149155) 410807
    Elkies28.K28Q042.datum380.translatedRoot Elkies28.K28Q042.datum381.translatedRoot Elkies28.K28Q042.datum382.translatedRoot
    Elkies28.K28Q042.datum380.exponent Elkies28.K28Q042.datum381.exponent Elkies28.K28Q042.datum382.exponent
    Elkies28.K28Q042.datum380.root Elkies28.K28Q042.datum381.root Elkies28.K28Q042.datum382.root
    34597 34598 34599
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum380 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum380 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum381 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum381 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum382 ∈ Elkies28.K28C172.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum382 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34599, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139420) =
      [(34597, 2), (34598, 2), (34599, 2)])

/-- Fully split scalar CSR row 139421, above 410999. -/
theorem row_139421 : ordinaryPi (FullData.A.row (139421 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 410999) := ⟨Elkies28.K28Q042.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139421 : Fin 149155) 410999
    Elkies28.K28Q042.datum389.translatedRoot Elkies28.K28Q042.datum390.translatedRoot Elkies28.K28Q042.datum391.translatedRoot
    Elkies28.K28Q042.datum389.exponent Elkies28.K28Q042.datum390.exponent Elkies28.K28Q042.datum391.exponent
    Elkies28.K28Q042.datum389.root Elkies28.K28Q042.datum390.root Elkies28.K28Q042.datum391.root
    34606 34607 34608
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum389 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum389 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum390 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum390 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum391 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum391 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34608, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139421) =
      [(34606, 2), (34607, 2), (34608, 2)])

/-- Fully split scalar CSR row 139422, above 411031. -/
theorem row_139422 : ordinaryPi (FullData.A.row (139422 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411031) := ⟨Elkies28.K28Q042.datum395.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139422 : Fin 149155) 411031
    Elkies28.K28Q042.datum395.translatedRoot Elkies28.K28Q042.datum396.translatedRoot Elkies28.K28Q042.datum397.translatedRoot
    Elkies28.K28Q042.datum395.exponent Elkies28.K28Q042.datum396.exponent Elkies28.K28Q042.datum397.exponent
    Elkies28.K28Q042.datum395.root Elkies28.K28Q042.datum396.root Elkies28.K28Q042.datum397.root
    34612 34613 34614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum395 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum395 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum395 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum396 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum396 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum396 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum397 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum397 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum397 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139422) =
      [(34612, 2), (34613, 2), (34614, 2)])

/-- Fully split scalar CSR row 139423, above 411067. -/
theorem row_139423 : ordinaryPi (FullData.A.row (139423 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411067) := ⟨Elkies28.K28Q042.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139423 : Fin 149155) 411067
    Elkies28.K28Q042.datum399.translatedRoot Elkies28.K28Q043.datum000.translatedRoot Elkies28.K28Q043.datum001.translatedRoot
    Elkies28.K28Q042.datum399.exponent Elkies28.K28Q043.datum000.exponent Elkies28.K28Q043.datum001.exponent
    Elkies28.K28Q042.datum399.root Elkies28.K28Q043.datum000.root Elkies28.K28Q043.datum001.root
    34616 34617 34618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum399 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum399 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum000 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum000 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum001 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum001 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139423) =
      [(34616, 2), (34617, 2), (34618, 2)])

/-- Fully split scalar CSR row 139424, above 411167. -/
theorem row_139424 : ordinaryPi (FullData.A.row (139424 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411167) := ⟨Elkies28.K28Q043.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139424 : Fin 149155) 411167
    Elkies28.K28Q043.datum007.translatedRoot Elkies28.K28Q043.datum008.translatedRoot Elkies28.K28Q043.datum009.translatedRoot
    Elkies28.K28Q043.datum007.exponent Elkies28.K28Q043.datum008.exponent Elkies28.K28Q043.datum009.exponent
    Elkies28.K28Q043.datum007.root Elkies28.K28Q043.datum008.root Elkies28.K28Q043.datum009.root
    34624 34625 34626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum007 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum007 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum008 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum008 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum009 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum009 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139424) =
      [(34624, 2), (34625, 2), (34626, 2)])

/-- Fully split scalar CSR row 139425, above 411251. -/
theorem row_139425 : ordinaryPi (FullData.A.row (139425 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411251) := ⟨Elkies28.K28Q043.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139425 : Fin 149155) 411251
    Elkies28.K28Q043.datum013.translatedRoot Elkies28.K28Q043.datum014.translatedRoot Elkies28.K28Q043.datum015.translatedRoot
    Elkies28.K28Q043.datum013.exponent Elkies28.K28Q043.datum014.exponent Elkies28.K28Q043.datum015.exponent
    Elkies28.K28Q043.datum013.root Elkies28.K28Q043.datum014.root Elkies28.K28Q043.datum015.root
    34630 34631 34632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum013 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum013 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum014 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum014 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum015 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum015 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139425) =
      [(34630, 2), (34631, 2), (34632, 2)])

/-- Fully split scalar CSR row 139426, above 411347. -/
theorem row_139426 : ordinaryPi (FullData.A.row (139426 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411347) := ⟨Elkies28.K28Q043.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139426 : Fin 149155) 411347
    Elkies28.K28Q043.datum019.translatedRoot Elkies28.K28Q043.datum020.translatedRoot Elkies28.K28Q043.datum021.translatedRoot
    Elkies28.K28Q043.datum019.exponent Elkies28.K28Q043.datum020.exponent Elkies28.K28Q043.datum021.exponent
    Elkies28.K28Q043.datum019.root Elkies28.K28Q043.datum020.root Elkies28.K28Q043.datum021.root
    34636 34637 34638
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum019 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum019 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum020 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum020 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum021 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum021 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34638, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139426) =
      [(34636, 2), (34637, 2), (34638, 2)])

/-- Fully split scalar CSR row 139427, above 411371. -/
theorem row_139427 : ordinaryPi (FullData.A.row (139427 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411371) := ⟨Elkies28.K28Q043.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139427 : Fin 149155) 411371
    Elkies28.K28Q043.datum023.translatedRoot Elkies28.K28Q043.datum024.translatedRoot Elkies28.K28Q043.datum025.translatedRoot
    Elkies28.K28Q043.datum023.exponent Elkies28.K28Q043.datum024.exponent Elkies28.K28Q043.datum025.exponent
    Elkies28.K28Q043.datum023.root Elkies28.K28Q043.datum024.root Elkies28.K28Q043.datum025.root
    34640 34641 34642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum023 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum023 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum024 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum024 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum025 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum025 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139427) =
      [(34640, 2), (34641, 2), (34642, 2)])

/-- Fully split scalar CSR row 139428, above 411443. -/
theorem row_139428 : ordinaryPi (FullData.A.row (139428 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411443) := ⟨Elkies28.K28Q043.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139428 : Fin 149155) 411443
    Elkies28.K28Q043.datum029.translatedRoot Elkies28.K28Q043.datum030.translatedRoot Elkies28.K28Q043.datum031.translatedRoot
    Elkies28.K28Q043.datum029.exponent Elkies28.K28Q043.datum030.exponent Elkies28.K28Q043.datum031.exponent
    Elkies28.K28Q043.datum029.root Elkies28.K28Q043.datum030.root Elkies28.K28Q043.datum031.root
    34646 34647 34648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum029 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum029 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum029 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum030 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum030 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum030 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum031 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum031 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139428) =
      [(34646, 2), (34647, 2), (34648, 2)])

/-- Fully split scalar CSR row 139429, above 411667. -/
theorem row_139429 : ordinaryPi (FullData.A.row (139429 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411667) := ⟨Elkies28.K28Q043.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139429 : Fin 149155) 411667
    Elkies28.K28Q043.datum046.translatedRoot Elkies28.K28Q043.datum047.translatedRoot Elkies28.K28Q043.datum048.translatedRoot
    Elkies28.K28Q043.datum046.exponent Elkies28.K28Q043.datum047.exponent Elkies28.K28Q043.datum048.exponent
    Elkies28.K28Q043.datum046.root Elkies28.K28Q043.datum047.root Elkies28.K28Q043.datum048.root
    34663 34664 34665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum046 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum046 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum046 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum047 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum047 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum048 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum048 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139429) =
      [(34663, 2), (34664, 2), (34665, 2)])

/-- Fully split scalar CSR row 139430, above 411709. -/
theorem row_139430 : ordinaryPi (FullData.A.row (139430 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411709) := ⟨Elkies28.K28Q043.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139430 : Fin 149155) 411709
    Elkies28.K28Q043.datum052.translatedRoot Elkies28.K28Q043.datum053.translatedRoot Elkies28.K28Q043.datum054.translatedRoot
    Elkies28.K28Q043.datum052.exponent Elkies28.K28Q043.datum053.exponent Elkies28.K28Q043.datum054.exponent
    Elkies28.K28Q043.datum052.root Elkies28.K28Q043.datum053.root Elkies28.K28Q043.datum054.root
    34669 34670 34671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum052 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum052 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum053 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum053 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum053 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum054 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum054 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139430) =
      [(34669, 2), (34670, 2), (34671, 2)])

/-- Fully split scalar CSR row 139431, above 411739. -/
theorem row_139431 : ordinaryPi (FullData.A.row (139431 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411739) := ⟨Elkies28.K28Q043.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139431 : Fin 149155) 411739
    Elkies28.K28Q043.datum056.translatedRoot Elkies28.K28Q043.datum057.translatedRoot Elkies28.K28Q043.datum058.translatedRoot
    Elkies28.K28Q043.datum056.exponent Elkies28.K28Q043.datum057.exponent Elkies28.K28Q043.datum058.exponent
    Elkies28.K28Q043.datum056.root Elkies28.K28Q043.datum057.root Elkies28.K28Q043.datum058.root
    34673 34674 34675
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum056 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum056 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum057 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum057 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum058 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum058 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34675, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139431) =
      [(34673, 2), (34674, 2), (34675, 2)])

/-- Fully split scalar CSR row 139432, above 411821. -/
theorem row_139432 : ordinaryPi (FullData.A.row (139432 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411821) := ⟨Elkies28.K28Q043.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139432 : Fin 149155) 411821
    Elkies28.K28Q043.datum063.translatedRoot Elkies28.K28Q043.datum064.translatedRoot Elkies28.K28Q043.datum065.translatedRoot
    Elkies28.K28Q043.datum063.exponent Elkies28.K28Q043.datum064.exponent Elkies28.K28Q043.datum065.exponent
    Elkies28.K28Q043.datum063.root Elkies28.K28Q043.datum064.root Elkies28.K28Q043.datum065.root
    34680 34681 34682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum063 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum063 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum064 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum064 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum065 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum065 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139432) =
      [(34680, 2), (34681, 2), (34682, 2)])

/-- Fully split scalar CSR row 139433, above 411833. -/
theorem row_139433 : ordinaryPi (FullData.A.row (139433 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411833) := ⟨Elkies28.K28Q043.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139433 : Fin 149155) 411833
    Elkies28.K28Q043.datum067.translatedRoot Elkies28.K28Q043.datum068.translatedRoot Elkies28.K28Q043.datum069.translatedRoot
    Elkies28.K28Q043.datum067.exponent Elkies28.K28Q043.datum068.exponent Elkies28.K28Q043.datum069.exponent
    Elkies28.K28Q043.datum067.root Elkies28.K28Q043.datum068.root Elkies28.K28Q043.datum069.root
    34684 34685 34686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum067 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum067 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum067 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum068 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum068 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum069 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum069 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139433) =
      [(34684, 2), (34685, 2), (34686, 2)])

/-- Fully split scalar CSR row 139434, above 411919. -/
theorem row_139434 : ordinaryPi (FullData.A.row (139434 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411919) := ⟨Elkies28.K28Q043.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139434 : Fin 149155) 411919
    Elkies28.K28Q043.datum071.translatedRoot Elkies28.K28Q043.datum072.translatedRoot Elkies28.K28Q043.datum073.translatedRoot
    Elkies28.K28Q043.datum071.exponent Elkies28.K28Q043.datum072.exponent Elkies28.K28Q043.datum073.exponent
    Elkies28.K28Q043.datum071.root Elkies28.K28Q043.datum072.root Elkies28.K28Q043.datum073.root
    34688 34689 34690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum071 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum071 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum071 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum072 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum072 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum072 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum073 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum073 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum073 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139434) =
      [(34688, 2), (34689, 2), (34690, 2)])

/-- Fully split scalar CSR row 139435, above 411937. -/
theorem row_139435 : ordinaryPi (FullData.A.row (139435 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 411937) := ⟨Elkies28.K28Q043.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139435 : Fin 149155) 411937
    Elkies28.K28Q043.datum075.translatedRoot Elkies28.K28Q043.datum076.translatedRoot Elkies28.K28Q043.datum077.translatedRoot
    Elkies28.K28Q043.datum075.exponent Elkies28.K28Q043.datum076.exponent Elkies28.K28Q043.datum077.exponent
    Elkies28.K28Q043.datum075.root Elkies28.K28Q043.datum076.root Elkies28.K28Q043.datum077.root
    34692 34693 34694
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum075 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum075 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum076 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum076 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum077 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum077 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34694, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139435) =
      [(34692, 2), (34693, 2), (34694, 2)])

/-- Fully split scalar CSR row 139436, above 412193. -/
theorem row_139436 : ordinaryPi (FullData.A.row (139436 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 412193) := ⟨Elkies28.K28Q043.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139436 : Fin 149155) 412193
    Elkies28.K28Q043.datum092.translatedRoot Elkies28.K28Q043.datum093.translatedRoot Elkies28.K28Q043.datum094.translatedRoot
    Elkies28.K28Q043.datum092.exponent Elkies28.K28Q043.datum093.exponent Elkies28.K28Q043.datum094.exponent
    Elkies28.K28Q043.datum092.root Elkies28.K28Q043.datum093.root Elkies28.K28Q043.datum094.root
    34709 34710 34711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum092 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum092 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum092 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum093 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum093 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum094 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum094 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum094 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139436) =
      [(34709, 2), (34710, 2), (34711, 2)])

/-- Fully split scalar CSR row 139437, above 412201. -/
theorem row_139437 : ordinaryPi (FullData.A.row (139437 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 412201) := ⟨Elkies28.K28Q043.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139437 : Fin 149155) 412201
    Elkies28.K28Q043.datum095.translatedRoot Elkies28.K28Q043.datum096.translatedRoot Elkies28.K28Q043.datum097.translatedRoot
    Elkies28.K28Q043.datum095.exponent Elkies28.K28Q043.datum096.exponent Elkies28.K28Q043.datum097.exponent
    Elkies28.K28Q043.datum095.root Elkies28.K28Q043.datum096.root Elkies28.K28Q043.datum097.root
    34712 34713 34714
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum095 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum095 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum096 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum096 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum097 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum097 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34714, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139437) =
      [(34712, 2), (34713, 2), (34714, 2)])

/-- Fully split scalar CSR row 139438, above 412303. -/
theorem row_139438 : ordinaryPi (FullData.A.row (139438 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 412303) := ⟨Elkies28.K28Q043.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139438 : Fin 149155) 412303
    Elkies28.K28Q043.datum103.translatedRoot Elkies28.K28Q043.datum104.translatedRoot Elkies28.K28Q043.datum105.translatedRoot
    Elkies28.K28Q043.datum103.exponent Elkies28.K28Q043.datum104.exponent Elkies28.K28Q043.datum105.exponent
    Elkies28.K28Q043.datum103.root Elkies28.K28Q043.datum104.root Elkies28.K28Q043.datum105.root
    34720 34721 34722
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum103 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum103 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum104 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum104 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum104 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum105 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum105 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum105 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34722, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139438) =
      [(34720, 2), (34721, 2), (34722, 2)])

/-- Fully split scalar CSR row 139439, above 412339. -/
theorem row_139439 : ordinaryPi (FullData.A.row (139439 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 412339) := ⟨Elkies28.K28Q043.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139439 : Fin 149155) 412339
    Elkies28.K28Q043.datum107.translatedRoot Elkies28.K28Q043.datum108.translatedRoot Elkies28.K28Q043.datum109.translatedRoot
    Elkies28.K28Q043.datum107.exponent Elkies28.K28Q043.datum108.exponent Elkies28.K28Q043.datum109.exponent
    Elkies28.K28Q043.datum107.root Elkies28.K28Q043.datum108.root Elkies28.K28Q043.datum109.root
    34724 34725 34726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum107 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum107 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum107 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum108 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum108 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum108 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum109 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum109 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum109 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139439) =
      [(34724, 2), (34725, 2), (34726, 2)])

/-- Fully split scalar CSR row 139440, above 412343. -/
theorem row_139440 : ordinaryPi (FullData.A.row (139440 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 412343) := ⟨Elkies28.K28Q043.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139440 : Fin 149155) 412343
    Elkies28.K28Q043.datum110.translatedRoot Elkies28.K28Q043.datum111.translatedRoot Elkies28.K28Q043.datum112.translatedRoot
    Elkies28.K28Q043.datum110.exponent Elkies28.K28Q043.datum111.exponent Elkies28.K28Q043.datum112.exponent
    Elkies28.K28Q043.datum110.root Elkies28.K28Q043.datum111.root Elkies28.K28Q043.datum112.root
    34727 34728 34729
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum110 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum110 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum111 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum111 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum112 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum112 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum112 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34729, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139440) =
      [(34727, 2), (34728, 2), (34729, 2)])

/-- Fully split scalar CSR row 139441, above 412457. -/
theorem row_139441 : ordinaryPi (FullData.A.row (139441 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 412457) := ⟨Elkies28.K28Q043.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139441 : Fin 149155) 412457
    Elkies28.K28Q043.datum114.translatedRoot Elkies28.K28Q043.datum115.translatedRoot Elkies28.K28Q043.datum116.translatedRoot
    Elkies28.K28Q043.datum114.exponent Elkies28.K28Q043.datum115.exponent Elkies28.K28Q043.datum116.exponent
    Elkies28.K28Q043.datum114.root Elkies28.K28Q043.datum115.root Elkies28.K28Q043.datum116.root
    34731 34732 34733
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum114 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum114 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum115 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum115 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum116 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum116 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum116 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34733, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139441) =
      [(34731, 2), (34732, 2), (34733, 2)])

/-- Fully split scalar CSR row 139442, above 412487. -/
theorem row_139442 : ordinaryPi (FullData.A.row (139442 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 412487) := ⟨Elkies28.K28Q043.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139442 : Fin 149155) 412487
    Elkies28.K28Q043.datum118.translatedRoot Elkies28.K28Q043.datum119.translatedRoot Elkies28.K28Q043.datum120.translatedRoot
    Elkies28.K28Q043.datum118.exponent Elkies28.K28Q043.datum119.exponent Elkies28.K28Q043.datum120.exponent
    Elkies28.K28Q043.datum118.root Elkies28.K28Q043.datum119.root Elkies28.K28Q043.datum120.root
    34735 34736 34737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum118 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum118 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum118 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum119 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum119 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum119 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum120 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum120 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139442) =
      [(34735, 2), (34736, 2), (34737, 2)])

/-- Fully split scalar CSR row 139443, above 412603. -/
theorem row_139443 : ordinaryPi (FullData.A.row (139443 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 412603) := ⟨Elkies28.K28Q043.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139443 : Fin 149155) 412603
    Elkies28.K28Q043.datum128.translatedRoot Elkies28.K28Q043.datum129.translatedRoot Elkies28.K28Q043.datum130.translatedRoot
    Elkies28.K28Q043.datum128.exponent Elkies28.K28Q043.datum129.exponent Elkies28.K28Q043.datum130.exponent
    Elkies28.K28Q043.datum128.root Elkies28.K28Q043.datum129.root Elkies28.K28Q043.datum130.root
    34745 34746 34747
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum128 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum128 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum129 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum129 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum130 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum130 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum130 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34747, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139443) =
      [(34745, 2), (34746, 2), (34747, 2)])

/-- Fully split scalar CSR row 139444, above 412639. -/
theorem row_139444 : ordinaryPi (FullData.A.row (139444 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 412639) := ⟨Elkies28.K28Q043.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139444 : Fin 149155) 412639
    Elkies28.K28Q043.datum133.translatedRoot Elkies28.K28Q043.datum134.translatedRoot Elkies28.K28Q043.datum135.translatedRoot
    Elkies28.K28Q043.datum133.exponent Elkies28.K28Q043.datum134.exponent Elkies28.K28Q043.datum135.exponent
    Elkies28.K28Q043.datum133.root Elkies28.K28Q043.datum134.root Elkies28.K28Q043.datum135.root
    34750 34751 34752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum133 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum133 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum133 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum134 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum134 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum134 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum135 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum135 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139444) =
      [(34750, 2), (34751, 2), (34752, 2)])

/-- Fully split scalar CSR row 139445, above 412667. -/
theorem row_139445 : ordinaryPi (FullData.A.row (139445 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 412667) := ⟨Elkies28.K28Q043.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139445 : Fin 149155) 412667
    Elkies28.K28Q043.datum138.translatedRoot Elkies28.K28Q043.datum139.translatedRoot Elkies28.K28Q043.datum140.translatedRoot
    Elkies28.K28Q043.datum138.exponent Elkies28.K28Q043.datum139.exponent Elkies28.K28Q043.datum140.exponent
    Elkies28.K28Q043.datum138.root Elkies28.K28Q043.datum139.root Elkies28.K28Q043.datum140.root
    34755 34756 34757
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum138 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum138 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum139 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum139 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum140 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum140 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34757, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139445) =
      [(34755, 2), (34756, 2), (34757, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
