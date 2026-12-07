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
/-- Fully split scalar CSR row 143246, above 717341. -/
theorem row_143246 : ordinaryPi (FullData.A.row (143246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 717341) := ⟨Elkies28.K28Z010.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143246 : Fin 149155) 717341
    Elkies28.K28Z010.datum245.translatedRoot Elkies28.K28Z010.datum246.translatedRoot Elkies28.K28Z010.datum247.translatedRoot
    Elkies28.K28Z010.datum245.exponent Elkies28.K28Z010.datum246.exponent Elkies28.K28Z010.datum247.exponent
    Elkies28.K28Z010.datum245.root Elkies28.K28Z010.datum246.root Elkies28.K28Z010.datum247.root
    57662 57663 57664
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum245 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum245 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum245 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum246 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum246 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum246 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum247 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum247 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum247 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57664, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143246) =
      [(57662, 2), (57663, 2), (57664, 2)])

/-- Fully split scalar CSR row 143247, above 717427. -/
theorem row_143247 : ordinaryPi (FullData.A.row (143247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 717427) := ⟨Elkies28.K28Z010.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143247 : Fin 149155) 717427
    Elkies28.K28Z010.datum250.translatedRoot Elkies28.K28Z010.datum251.translatedRoot Elkies28.K28Z010.datum252.translatedRoot
    Elkies28.K28Z010.datum250.exponent Elkies28.K28Z010.datum251.exponent Elkies28.K28Z010.datum252.exponent
    Elkies28.K28Z010.datum250.root Elkies28.K28Z010.datum251.root Elkies28.K28Z010.datum252.root
    57667 57668 57669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum250 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum250 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum250 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum251 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum251 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum251 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum252 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum252 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum252 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143247) =
      [(57667, 2), (57668, 2), (57669, 2)])

/-- Fully split scalar CSR row 143248, above 717449. -/
theorem row_143248 : ordinaryPi (FullData.A.row (143248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 717449) := ⟨Elkies28.K28Z010.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143248 : Fin 149155) 717449
    Elkies28.K28Z010.datum254.translatedRoot Elkies28.K28Z010.datum255.translatedRoot Elkies28.K28Z010.datum256.translatedRoot
    Elkies28.K28Z010.datum254.exponent Elkies28.K28Z010.datum255.exponent Elkies28.K28Z010.datum256.exponent
    Elkies28.K28Z010.datum254.root Elkies28.K28Z010.datum255.root Elkies28.K28Z010.datum256.root
    57671 57672 57673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum254 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum254 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum254 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum255 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum255 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum255 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum256 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum256 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum256 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143248) =
      [(57671, 2), (57672, 2), (57673, 2)])

/-- Fully split scalar CSR row 143249, above 717463. -/
theorem row_143249 : ordinaryPi (FullData.A.row (143249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 717463) := ⟨Elkies28.K28Z010.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143249 : Fin 149155) 717463
    Elkies28.K28Z010.datum257.translatedRoot Elkies28.K28Z010.datum258.translatedRoot Elkies28.K28Z010.datum259.translatedRoot
    Elkies28.K28Z010.datum257.exponent Elkies28.K28Z010.datum258.exponent Elkies28.K28Z010.datum259.exponent
    Elkies28.K28Z010.datum257.root Elkies28.K28Z010.datum258.root Elkies28.K28Z010.datum259.root
    57674 57675 57676
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum257 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum257 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum257 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum258 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum258 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum258 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum259 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum259 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum259 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57676, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143249) =
      [(57674, 2), (57675, 2), (57676, 2)])

/-- Fully split scalar CSR row 143250, above 717533. -/
theorem row_143250 : ordinaryPi (FullData.A.row (143250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 717533) := ⟨Elkies28.K28Z010.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143250 : Fin 149155) 717533
    Elkies28.K28Z010.datum262.translatedRoot Elkies28.K28Z010.datum263.translatedRoot Elkies28.K28Z010.datum264.translatedRoot
    Elkies28.K28Z010.datum262.exponent Elkies28.K28Z010.datum263.exponent Elkies28.K28Z010.datum264.exponent
    Elkies28.K28Z010.datum262.root Elkies28.K28Z010.datum263.root Elkies28.K28Z010.datum264.root
    57679 57680 57681
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum262 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum262 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum262 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum263 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum263 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum263 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum264 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum264 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum264 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57681, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143250) =
      [(57679, 2), (57680, 2), (57681, 2)])

/-- Fully split scalar CSR row 143251, above 717719. -/
theorem row_143251 : ordinaryPi (FullData.A.row (143251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 717719) := ⟨Elkies28.K28Z010.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143251 : Fin 149155) 717719
    Elkies28.K28Z010.datum274.translatedRoot Elkies28.K28Z010.datum275.translatedRoot Elkies28.K28Z010.datum276.translatedRoot
    Elkies28.K28Z010.datum274.exponent Elkies28.K28Z010.datum275.exponent Elkies28.K28Z010.datum276.exponent
    Elkies28.K28Z010.datum274.root Elkies28.K28Z010.datum275.root Elkies28.K28Z010.datum276.root
    57691 57692 57693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum274 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum274 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum274 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum275 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum275 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum275 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum276 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum276 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum276 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143251) =
      [(57691, 2), (57692, 2), (57693, 2)])

/-- Fully split scalar CSR row 143252, above 717817. -/
theorem row_143252 : ordinaryPi (FullData.A.row (143252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 717817) := ⟨Elkies28.K28Z010.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143252 : Fin 149155) 717817
    Elkies28.K28Z010.datum278.translatedRoot Elkies28.K28Z010.datum279.translatedRoot Elkies28.K28Z010.datum280.translatedRoot
    Elkies28.K28Z010.datum278.exponent Elkies28.K28Z010.datum279.exponent Elkies28.K28Z010.datum280.exponent
    Elkies28.K28Z010.datum278.root Elkies28.K28Z010.datum279.root Elkies28.K28Z010.datum280.root
    57695 57696 57697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum278 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum278 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum278 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum279 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum279 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum279 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum280 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum280 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum280 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143252) =
      [(57695, 2), (57696, 2), (57697, 2)])

/-- Fully split scalar CSR row 143253, above 718139. -/
theorem row_143253 : ordinaryPi (FullData.A.row (143253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 718139) := ⟨Elkies28.K28Z010.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143253 : Fin 149155) 718139
    Elkies28.K28Z010.datum292.translatedRoot Elkies28.K28Z010.datum293.translatedRoot Elkies28.K28Z010.datum294.translatedRoot
    Elkies28.K28Z010.datum292.exponent Elkies28.K28Z010.datum293.exponent Elkies28.K28Z010.datum294.exponent
    Elkies28.K28Z010.datum292.root Elkies28.K28Z010.datum293.root Elkies28.K28Z010.datum294.root
    57709 57710 57711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum292 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum292 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum292 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum293 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum293 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum293 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum294 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum294 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum294 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143253) =
      [(57709, 2), (57710, 2), (57711, 2)])

/-- Fully split scalar CSR row 143254, above 718163. -/
theorem row_143254 : ordinaryPi (FullData.A.row (143254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 718163) := ⟨Elkies28.K28Z010.datum295.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143254 : Fin 149155) 718163
    Elkies28.K28Z010.datum295.translatedRoot Elkies28.K28Z010.datum296.translatedRoot Elkies28.K28Z010.datum297.translatedRoot
    Elkies28.K28Z010.datum295.exponent Elkies28.K28Z010.datum296.exponent Elkies28.K28Z010.datum297.exponent
    Elkies28.K28Z010.datum295.root Elkies28.K28Z010.datum296.root Elkies28.K28Z010.datum297.root
    57712 57713 57714
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum295 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum295 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum295 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum296 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum296 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum296 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum297 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum297 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum297 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57714, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143254) =
      [(57712, 2), (57713, 2), (57714, 2)])

/-- Fully split scalar CSR row 143255, above 718171. -/
theorem row_143255 : ordinaryPi (FullData.A.row (143255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 718171) := ⟨Elkies28.K28Z010.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143255 : Fin 149155) 718171
    Elkies28.K28Z010.datum299.translatedRoot Elkies28.K28Z010.datum300.translatedRoot Elkies28.K28Z010.datum301.translatedRoot
    Elkies28.K28Z010.datum299.exponent Elkies28.K28Z010.datum300.exponent Elkies28.K28Z010.datum301.exponent
    Elkies28.K28Z010.datum299.root Elkies28.K28Z010.datum300.root Elkies28.K28Z010.datum301.root
    57716 57717 57718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum299 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum299 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum299 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum300 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum300 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum300 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum301 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum301 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum301 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143255) =
      [(57716, 2), (57717, 2), (57718, 2)])

/-- Fully split scalar CSR row 143256, above 718271. -/
theorem row_143256 : ordinaryPi (FullData.A.row (143256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 718271) := ⟨Elkies28.K28Z010.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143256 : Fin 149155) 718271
    Elkies28.K28Z010.datum303.translatedRoot Elkies28.K28Z010.datum304.translatedRoot Elkies28.K28Z010.datum305.translatedRoot
    Elkies28.K28Z010.datum303.exponent Elkies28.K28Z010.datum304.exponent Elkies28.K28Z010.datum305.exponent
    Elkies28.K28Z010.datum303.root Elkies28.K28Z010.datum304.root Elkies28.K28Z010.datum305.root
    57720 57721 57722
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum303 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum303 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum303 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum304 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum304 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum304 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum305 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum305 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum305 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57722, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143256) =
      [(57720, 2), (57721, 2), (57722, 2)])

/-- Fully split scalar CSR row 143257, above 718331. -/
theorem row_143257 : ordinaryPi (FullData.A.row (143257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 718331) := ⟨Elkies28.K28Z010.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143257 : Fin 149155) 718331
    Elkies28.K28Z010.datum308.translatedRoot Elkies28.K28Z010.datum309.translatedRoot Elkies28.K28Z010.datum310.translatedRoot
    Elkies28.K28Z010.datum308.exponent Elkies28.K28Z010.datum309.exponent Elkies28.K28Z010.datum310.exponent
    Elkies28.K28Z010.datum308.root Elkies28.K28Z010.datum309.root Elkies28.K28Z010.datum310.root
    57725 57726 57727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum308 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum308 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum308 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum309 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum309 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum309 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum310 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum310 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum310 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143257) =
      [(57725, 2), (57726, 2), (57727, 2)])

/-- Fully split scalar CSR row 143258, above 718337. -/
theorem row_143258 : ordinaryPi (FullData.A.row (143258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 718337) := ⟨Elkies28.K28Z010.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143258 : Fin 149155) 718337
    Elkies28.K28Z010.datum311.translatedRoot Elkies28.K28Z010.datum312.translatedRoot Elkies28.K28Z010.datum313.translatedRoot
    Elkies28.K28Z010.datum311.exponent Elkies28.K28Z010.datum312.exponent Elkies28.K28Z010.datum313.exponent
    Elkies28.K28Z010.datum311.root Elkies28.K28Z010.datum312.root Elkies28.K28Z010.datum313.root
    57728 57729 57730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum311 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum311 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum311 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum312 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum312 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum312 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum313 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum313 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum313 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143258) =
      [(57728, 2), (57729, 2), (57730, 2)])

/-- Fully split scalar CSR row 143259, above 718381. -/
theorem row_143259 : ordinaryPi (FullData.A.row (143259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 718381) := ⟨Elkies28.K28Z010.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143259 : Fin 149155) 718381
    Elkies28.K28Z010.datum315.translatedRoot Elkies28.K28Z010.datum316.translatedRoot Elkies28.K28Z010.datum317.translatedRoot
    Elkies28.K28Z010.datum315.exponent Elkies28.K28Z010.datum316.exponent Elkies28.K28Z010.datum317.exponent
    Elkies28.K28Z010.datum315.root Elkies28.K28Z010.datum316.root Elkies28.K28Z010.datum317.root
    57732 57733 57734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum315 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum315 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum315 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum316 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum316 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum316 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum317 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum317 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum317 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143259) =
      [(57732, 2), (57733, 2), (57734, 2)])

/-- Fully split scalar CSR row 143260, above 718457. -/
theorem row_143260 : ordinaryPi (FullData.A.row (143260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 718457) := ⟨Elkies28.K28Z010.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143260 : Fin 149155) 718457
    Elkies28.K28Z010.datum324.translatedRoot Elkies28.K28Z010.datum325.translatedRoot Elkies28.K28Z010.datum326.translatedRoot
    Elkies28.K28Z010.datum324.exponent Elkies28.K28Z010.datum325.exponent Elkies28.K28Z010.datum326.exponent
    Elkies28.K28Z010.datum324.root Elkies28.K28Z010.datum325.root Elkies28.K28Z010.datum326.root
    57741 57742 57743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum324 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum324 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum324 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum325 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum325 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum325 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum326 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum326 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum326 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143260) =
      [(57741, 2), (57742, 2), (57743, 2)])

/-- Fully split scalar CSR row 143261, above 718723. -/
theorem row_143261 : ordinaryPi (FullData.A.row (143261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 718723) := ⟨Elkies28.K28Z010.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143261 : Fin 149155) 718723
    Elkies28.K28Z010.datum336.translatedRoot Elkies28.K28Z010.datum337.translatedRoot Elkies28.K28Z010.datum338.translatedRoot
    Elkies28.K28Z010.datum336.exponent Elkies28.K28Z010.datum337.exponent Elkies28.K28Z010.datum338.exponent
    Elkies28.K28Z010.datum336.root Elkies28.K28Z010.datum337.root Elkies28.K28Z010.datum338.root
    57753 57754 57755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum336 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum336 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum336 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum337 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum337 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum337 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum338 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum338 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum338 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143261) =
      [(57753, 2), (57754, 2), (57755, 2)])

/-- Fully split scalar CSR row 143262, above 718813. -/
theorem row_143262 : ordinaryPi (FullData.A.row (143262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 718813) := ⟨Elkies28.K28Z010.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143262 : Fin 149155) 718813
    Elkies28.K28Z010.datum342.translatedRoot Elkies28.K28Z010.datum343.translatedRoot Elkies28.K28Z010.datum344.translatedRoot
    Elkies28.K28Z010.datum342.exponent Elkies28.K28Z010.datum343.exponent Elkies28.K28Z010.datum344.exponent
    Elkies28.K28Z010.datum342.root Elkies28.K28Z010.datum343.root Elkies28.K28Z010.datum344.root
    57759 57760 57761
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum342 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum342 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum342 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum343 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum343 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum343 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum344 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum344 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum344 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57761, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143262) =
      [(57759, 2), (57760, 2), (57761, 2)])

/-- Fully split scalar CSR row 143263, above 718931. -/
theorem row_143263 : ordinaryPi (FullData.A.row (143263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 718931) := ⟨Elkies28.K28Z010.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143263 : Fin 149155) 718931
    Elkies28.K28Z010.datum348.translatedRoot Elkies28.K28Z010.datum349.translatedRoot Elkies28.K28Z010.datum350.translatedRoot
    Elkies28.K28Z010.datum348.exponent Elkies28.K28Z010.datum349.exponent Elkies28.K28Z010.datum350.exponent
    Elkies28.K28Z010.datum348.root Elkies28.K28Z010.datum349.root Elkies28.K28Z010.datum350.root
    57765 57766 57767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum348 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum348 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum348 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum349 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum349 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum349 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum350 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum350 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum350 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143263) =
      [(57765, 2), (57766, 2), (57767, 2)])

/-- Fully split scalar CSR row 143264, above 719041. -/
theorem row_143264 : ordinaryPi (FullData.A.row (143264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719041) := ⟨Elkies28.K28Z010.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143264 : Fin 149155) 719041
    Elkies28.K28Z010.datum354.translatedRoot Elkies28.K28Z010.datum355.translatedRoot Elkies28.K28Z010.datum356.translatedRoot
    Elkies28.K28Z010.datum354.exponent Elkies28.K28Z010.datum355.exponent Elkies28.K28Z010.datum356.exponent
    Elkies28.K28Z010.datum354.root Elkies28.K28Z010.datum355.root Elkies28.K28Z010.datum356.root
    57771 57772 57773
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum354 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum354 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum354 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum355 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum355 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum355 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum356 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum356 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum356 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57773, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143264) =
      [(57771, 2), (57772, 2), (57773, 2)])

/-- Fully split scalar CSR row 143265, above 719063. -/
theorem row_143265 : ordinaryPi (FullData.A.row (143265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719063) := ⟨Elkies28.K28Z010.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143265 : Fin 149155) 719063
    Elkies28.K28Z010.datum358.translatedRoot Elkies28.K28Z010.datum359.translatedRoot Elkies28.K28Z010.datum360.translatedRoot
    Elkies28.K28Z010.datum358.exponent Elkies28.K28Z010.datum359.exponent Elkies28.K28Z010.datum360.exponent
    Elkies28.K28Z010.datum358.root Elkies28.K28Z010.datum359.root Elkies28.K28Z010.datum360.root
    57775 57776 57777
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum358 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum358 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum358 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum359 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum359 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum359 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum360 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum360 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum360 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57777, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143265) =
      [(57775, 2), (57776, 2), (57777, 2)])

/-- Fully split scalar CSR row 143266, above 719119. -/
theorem row_143266 : ordinaryPi (FullData.A.row (143266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719119) := ⟨Elkies28.K28Z010.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143266 : Fin 149155) 719119
    Elkies28.K28Z010.datum362.translatedRoot Elkies28.K28Z010.datum363.translatedRoot Elkies28.K28Z010.datum364.translatedRoot
    Elkies28.K28Z010.datum362.exponent Elkies28.K28Z010.datum363.exponent Elkies28.K28Z010.datum364.exponent
    Elkies28.K28Z010.datum362.root Elkies28.K28Z010.datum363.root Elkies28.K28Z010.datum364.root
    57779 57780 57781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum362 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum362 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum362 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum363 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum363 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum363 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum364 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum364 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum364 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143266) =
      [(57779, 2), (57780, 2), (57781, 2)])

/-- Fully split scalar CSR row 143267, above 719149. -/
theorem row_143267 : ordinaryPi (FullData.A.row (143267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719149) := ⟨Elkies28.K28Z010.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143267 : Fin 149155) 719149
    Elkies28.K28Z010.datum366.translatedRoot Elkies28.K28Z010.datum367.translatedRoot Elkies28.K28Z010.datum368.translatedRoot
    Elkies28.K28Z010.datum366.exponent Elkies28.K28Z010.datum367.exponent Elkies28.K28Z010.datum368.exponent
    Elkies28.K28Z010.datum366.root Elkies28.K28Z010.datum367.root Elkies28.K28Z010.datum368.root
    57783 57784 57785
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum366 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum366 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum366 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum367 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum367 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum367 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum368 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum368 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum368 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57785, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143267) =
      [(57783, 2), (57784, 2), (57785, 2)])

/-- Fully split scalar CSR row 143268, above 719177. -/
theorem row_143268 : ordinaryPi (FullData.A.row (143268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719177) := ⟨Elkies28.K28Z010.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143268 : Fin 149155) 719177
    Elkies28.K28Z010.datum370.translatedRoot Elkies28.K28Z010.datum371.translatedRoot Elkies28.K28Z010.datum372.translatedRoot
    Elkies28.K28Z010.datum370.exponent Elkies28.K28Z010.datum371.exponent Elkies28.K28Z010.datum372.exponent
    Elkies28.K28Z010.datum370.root Elkies28.K28Z010.datum371.root Elkies28.K28Z010.datum372.root
    57787 57788 57789
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum370 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum370 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum370 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum371 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum371 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum371 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum372 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum372 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum372 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57789, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143268) =
      [(57787, 2), (57788, 2), (57789, 2)])

/-- Fully split scalar CSR row 143269, above 719267. -/
theorem row_143269 : ordinaryPi (FullData.A.row (143269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719267) := ⟨Elkies28.K28Z010.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143269 : Fin 149155) 719267
    Elkies28.K28Z010.datum376.translatedRoot Elkies28.K28Z010.datum377.translatedRoot Elkies28.K28Z010.datum378.translatedRoot
    Elkies28.K28Z010.datum376.exponent Elkies28.K28Z010.datum377.exponent Elkies28.K28Z010.datum378.exponent
    Elkies28.K28Z010.datum376.root Elkies28.K28Z010.datum377.root Elkies28.K28Z010.datum378.root
    57793 57794 57795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum376 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum376 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum376 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum377 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum377 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum377 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum378 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum378 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum378 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143269) =
      [(57793, 2), (57794, 2), (57795, 2)])

/-- Fully split scalar CSR row 143270, above 719447. -/
theorem row_143270 : ordinaryPi (FullData.A.row (143270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719447) := ⟨Elkies28.K28Z010.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143270 : Fin 149155) 719447
    Elkies28.K28Z010.datum387.translatedRoot Elkies28.K28Z010.datum388.translatedRoot Elkies28.K28Z010.datum389.translatedRoot
    Elkies28.K28Z010.datum387.exponent Elkies28.K28Z010.datum388.exponent Elkies28.K28Z010.datum389.exponent
    Elkies28.K28Z010.datum387.root Elkies28.K28Z010.datum388.root Elkies28.K28Z010.datum389.root
    57804 57805 57806
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum387 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum387 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum387 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum388 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum388 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum388 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum389 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum389 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum389 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57806, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143270) =
      [(57804, 2), (57805, 2), (57806, 2)])

/-- Fully split scalar CSR row 143271, above 719533. -/
theorem row_143271 : ordinaryPi (FullData.A.row (143271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719533) := ⟨Elkies28.K28Z010.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143271 : Fin 149155) 719533
    Elkies28.K28Z010.datum391.translatedRoot Elkies28.K28Z010.datum392.translatedRoot Elkies28.K28Z010.datum393.translatedRoot
    Elkies28.K28Z010.datum391.exponent Elkies28.K28Z010.datum392.exponent Elkies28.K28Z010.datum393.exponent
    Elkies28.K28Z010.datum391.root Elkies28.K28Z010.datum392.root Elkies28.K28Z010.datum393.root
    57808 57809 57810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum391 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum391 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum391 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum392 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum392 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum392 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum393 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum393 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum393 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143271) =
      [(57808, 2), (57809, 2), (57810, 2)])

/-- Fully split scalar CSR row 143272, above 719573. -/
theorem row_143272 : ordinaryPi (FullData.A.row (143272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719573) := ⟨Elkies28.K28Z010.datum395.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143272 : Fin 149155) 719573
    Elkies28.K28Z010.datum395.translatedRoot Elkies28.K28Z010.datum396.translatedRoot Elkies28.K28Z010.datum397.translatedRoot
    Elkies28.K28Z010.datum395.exponent Elkies28.K28Z010.datum396.exponent Elkies28.K28Z010.datum397.exponent
    Elkies28.K28Z010.datum395.root Elkies28.K28Z010.datum396.root Elkies28.K28Z010.datum397.root
    57812 57813 57814
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum395 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum395 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum395 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum396 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum396 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum396 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum397 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum397 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum397 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57814, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143272) =
      [(57812, 2), (57813, 2), (57814, 2)])

/-- Fully split scalar CSR row 143273, above 719681. -/
theorem row_143273 : ordinaryPi (FullData.A.row (143273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719681) := ⟨Elkies28.K28Z010.datum400.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143273 : Fin 149155) 719681
    Elkies28.K28Z010.datum400.translatedRoot Elkies28.K28Z010.datum401.translatedRoot Elkies28.K28Z010.datum402.translatedRoot
    Elkies28.K28Z010.datum400.exponent Elkies28.K28Z010.datum401.exponent Elkies28.K28Z010.datum402.exponent
    Elkies28.K28Z010.datum400.root Elkies28.K28Z010.datum401.root Elkies28.K28Z010.datum402.root
    57817 57818 57819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum400 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum400 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum400 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum401 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum401 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum401 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum401 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum401 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum402 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum402 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum402 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143273) =
      [(57817, 2), (57818, 2), (57819, 2)])

/-- Fully split scalar CSR row 143274, above 719683. -/
theorem row_143274 : ordinaryPi (FullData.A.row (143274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719683) := ⟨Elkies28.K28Z010.datum403.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143274 : Fin 149155) 719683
    Elkies28.K28Z010.datum403.translatedRoot Elkies28.K28Z010.datum404.translatedRoot Elkies28.K28Z010.datum405.translatedRoot
    Elkies28.K28Z010.datum403.exponent Elkies28.K28Z010.datum404.exponent Elkies28.K28Z010.datum405.exponent
    Elkies28.K28Z010.datum403.root Elkies28.K28Z010.datum404.root Elkies28.K28Z010.datum405.root
    57820 57821 57822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum403 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum403 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum403 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum404 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum404 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum404 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum405 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum405 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum405 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143274) =
      [(57820, 2), (57821, 2), (57822, 2)])

/-- Fully split scalar CSR row 143275, above 719717. -/
theorem row_143275 : ordinaryPi (FullData.A.row (143275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719717) := ⟨Elkies28.K28Z010.datum408.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143275 : Fin 149155) 719717
    Elkies28.K28Z010.datum408.translatedRoot Elkies28.K28Z010.datum409.translatedRoot Elkies28.K28Z010.datum410.translatedRoot
    Elkies28.K28Z010.datum408.exponent Elkies28.K28Z010.datum409.exponent Elkies28.K28Z010.datum410.exponent
    Elkies28.K28Z010.datum408.root Elkies28.K28Z010.datum409.root Elkies28.K28Z010.datum410.root
    57825 57826 57827
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum408 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum408 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum408 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum409 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum409 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum409 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum410 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum410 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum410 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57827, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143275) =
      [(57825, 2), (57826, 2), (57827, 2)])

/-- Fully split scalar CSR row 143276, above 719723. -/
theorem row_143276 : ordinaryPi (FullData.A.row (143276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719723) := ⟨Elkies28.K28Z010.datum411.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143276 : Fin 149155) 719723
    Elkies28.K28Z010.datum411.translatedRoot Elkies28.K28Z010.datum412.translatedRoot Elkies28.K28Z010.datum413.translatedRoot
    Elkies28.K28Z010.datum411.exponent Elkies28.K28Z010.datum412.exponent Elkies28.K28Z010.datum413.exponent
    Elkies28.K28Z010.datum411.root Elkies28.K28Z010.datum412.root Elkies28.K28Z010.datum413.root
    57828 57829 57830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum411 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum411 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum411 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum412 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum412 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum412 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum413 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum413 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum413 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum413 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum413 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143276) =
      [(57828, 2), (57829, 2), (57830, 2)])

/-- Fully split scalar CSR row 143277, above 719903. -/
theorem row_143277 : ordinaryPi (FullData.A.row (143277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719903) := ⟨Elkies28.K28Z010.datum420.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143277 : Fin 149155) 719903
    Elkies28.K28Z010.datum420.translatedRoot Elkies28.K28Z010.datum421.translatedRoot Elkies28.K28Z010.datum422.translatedRoot
    Elkies28.K28Z010.datum420.exponent Elkies28.K28Z010.datum421.exponent Elkies28.K28Z010.datum422.exponent
    Elkies28.K28Z010.datum420.root Elkies28.K28Z010.datum421.root Elkies28.K28Z010.datum422.root
    57837 57838 57839
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum420 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum420 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum420 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum421 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum421 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum421 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum422 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum422 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum422 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57839, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143277) =
      [(57837, 2), (57838, 2), (57839, 2)])

/-- Fully split scalar CSR row 143278, above 719947. -/
theorem row_143278 : ordinaryPi (FullData.A.row (143278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719947) := ⟨Elkies28.K28Z010.datum424.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143278 : Fin 149155) 719947
    Elkies28.K28Z010.datum424.translatedRoot Elkies28.K28Z010.datum425.translatedRoot Elkies28.K28Z010.datum426.translatedRoot
    Elkies28.K28Z010.datum424.exponent Elkies28.K28Z010.datum425.exponent Elkies28.K28Z010.datum426.exponent
    Elkies28.K28Z010.datum424.root Elkies28.K28Z010.datum425.root Elkies28.K28Z010.datum426.root
    57841 57842 57843
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum424 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum424 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum424 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum425 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum425 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum425 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum426 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum426 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum426 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57843, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143278) =
      [(57841, 2), (57842, 2), (57843, 2)])

/-- Fully split scalar CSR row 143279, above 719981. -/
theorem row_143279 : ordinaryPi (FullData.A.row (143279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 719981) := ⟨Elkies28.K28Z010.datum429.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143279 : Fin 149155) 719981
    Elkies28.K28Z010.datum429.translatedRoot Elkies28.K28Z010.datum430.translatedRoot Elkies28.K28Z010.datum431.translatedRoot
    Elkies28.K28Z010.datum429.exponent Elkies28.K28Z010.datum430.exponent Elkies28.K28Z010.datum431.exponent
    Elkies28.K28Z010.datum429.root Elkies28.K28Z010.datum430.root Elkies28.K28Z010.datum431.root
    57846 57847 57848
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum429 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum429 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum429 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum430 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum430 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum430 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum431 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum431 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum431 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57848, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143279) =
      [(57846, 2), (57847, 2), (57848, 2)])

/-- Fully split scalar CSR row 143280, above 720007. -/
theorem row_143280 : ordinaryPi (FullData.A.row (143280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720007) := ⟨Elkies28.K28Z010.datum432.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143280 : Fin 149155) 720007
    Elkies28.K28Z010.datum432.translatedRoot Elkies28.K28Z010.datum433.translatedRoot Elkies28.K28Z010.datum434.translatedRoot
    Elkies28.K28Z010.datum432.exponent Elkies28.K28Z010.datum433.exponent Elkies28.K28Z010.datum434.exponent
    Elkies28.K28Z010.datum432.root Elkies28.K28Z010.datum433.root Elkies28.K28Z010.datum434.root
    57849 57850 57851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum432 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum432 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum432 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum433 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum433 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum433 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum434 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum434 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum434 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143280) =
      [(57849, 2), (57850, 2), (57851, 2)])

/-- Fully split scalar CSR row 143281, above 720053. -/
theorem row_143281 : ordinaryPi (FullData.A.row (143281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720053) := ⟨Elkies28.K28Z010.datum437.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143281 : Fin 149155) 720053
    Elkies28.K28Z010.datum437.translatedRoot Elkies28.K28Z010.datum438.translatedRoot Elkies28.K28Z010.datum439.translatedRoot
    Elkies28.K28Z010.datum437.exponent Elkies28.K28Z010.datum438.exponent Elkies28.K28Z010.datum439.exponent
    Elkies28.K28Z010.datum437.root Elkies28.K28Z010.datum438.root Elkies28.K28Z010.datum439.root
    57854 57855 57856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum437 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum437 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum437 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum438 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum438 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum438 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum439 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum439 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum439 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143281) =
      [(57854, 2), (57855, 2), (57856, 2)])

/-- Fully split scalar CSR row 143282, above 720229. -/
theorem row_143282 : ordinaryPi (FullData.A.row (143282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720229) := ⟨Elkies28.K28Z010.datum449.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143282 : Fin 149155) 720229
    Elkies28.K28Z010.datum449.translatedRoot Elkies28.K28Z010.datum450.translatedRoot Elkies28.K28Z010.datum451.translatedRoot
    Elkies28.K28Z010.datum449.exponent Elkies28.K28Z010.datum450.exponent Elkies28.K28Z010.datum451.exponent
    Elkies28.K28Z010.datum449.root Elkies28.K28Z010.datum450.root Elkies28.K28Z010.datum451.root
    57866 57867 57868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum449 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum449 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum449 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum450 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum450 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum450 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum451 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum451 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum451 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143282) =
      [(57866, 2), (57867, 2), (57868, 2)])

/-- Fully split scalar CSR row 143283, above 720299. -/
theorem row_143283 : ordinaryPi (FullData.A.row (143283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720299) := ⟨Elkies28.K28Z010.datum456.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143283 : Fin 149155) 720299
    Elkies28.K28Z010.datum456.translatedRoot Elkies28.K28Z010.datum457.translatedRoot Elkies28.K28Z010.datum458.translatedRoot
    Elkies28.K28Z010.datum456.exponent Elkies28.K28Z010.datum457.exponent Elkies28.K28Z010.datum458.exponent
    Elkies28.K28Z010.datum456.root Elkies28.K28Z010.datum457.root Elkies28.K28Z010.datum458.root
    57873 57874 57875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum456 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum456 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum456 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum457 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum457 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum457 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum458 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum458 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum458 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143283) =
      [(57873, 2), (57874, 2), (57875, 2)])

/-- Fully split scalar CSR row 143284, above 720397. -/
theorem row_143284 : ordinaryPi (FullData.A.row (143284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720397) := ⟨Elkies28.K28Z010.datum462.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143284 : Fin 149155) 720397
    Elkies28.K28Z010.datum462.translatedRoot Elkies28.K28Z010.datum463.translatedRoot Elkies28.K28Z010.datum464.translatedRoot
    Elkies28.K28Z010.datum462.exponent Elkies28.K28Z010.datum463.exponent Elkies28.K28Z010.datum464.exponent
    Elkies28.K28Z010.datum462.root Elkies28.K28Z010.datum463.root Elkies28.K28Z010.datum464.root
    57879 57880 57881
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum462 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum462 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum462 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum463 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum463 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum463 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum464 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum464 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum464 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57881, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143284) =
      [(57879, 2), (57880, 2), (57881, 2)])

/-- Fully split scalar CSR row 143285, above 720413. -/
theorem row_143285 : ordinaryPi (FullData.A.row (143285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720413) := ⟨Elkies28.K28Z010.datum467.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143285 : Fin 149155) 720413
    Elkies28.K28Z010.datum467.translatedRoot Elkies28.K28Z010.datum468.translatedRoot Elkies28.K28Z010.datum469.translatedRoot
    Elkies28.K28Z010.datum467.exponent Elkies28.K28Z010.datum468.exponent Elkies28.K28Z010.datum469.exponent
    Elkies28.K28Z010.datum467.root Elkies28.K28Z010.datum468.root Elkies28.K28Z010.datum469.root
    57884 57885 57886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum467 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum467 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum467 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum468 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum468 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum468 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum469 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum469 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum469 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143285) =
      [(57884, 2), (57885, 2), (57886, 2)])

/-- Fully split scalar CSR row 143286, above 720439. -/
theorem row_143286 : ordinaryPi (FullData.A.row (143286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720439) := ⟨Elkies28.K28Z010.datum470.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143286 : Fin 149155) 720439
    Elkies28.K28Z010.datum470.translatedRoot Elkies28.K28Z010.datum471.translatedRoot Elkies28.K28Z010.datum472.translatedRoot
    Elkies28.K28Z010.datum470.exponent Elkies28.K28Z010.datum471.exponent Elkies28.K28Z010.datum472.exponent
    Elkies28.K28Z010.datum470.root Elkies28.K28Z010.datum471.root Elkies28.K28Z010.datum472.root
    57887 57888 57889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum470 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum470 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum470 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum471 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum471 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum471 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum472 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum472 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum472 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143286) =
      [(57887, 2), (57888, 2), (57889, 2)])

/-- Fully split scalar CSR row 143287, above 720481. -/
theorem row_143287 : ordinaryPi (FullData.A.row (143287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720481) := ⟨Elkies28.K28Z010.datum473.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143287 : Fin 149155) 720481
    Elkies28.K28Z010.datum473.translatedRoot Elkies28.K28Z010.datum474.translatedRoot Elkies28.K28Z010.datum475.translatedRoot
    Elkies28.K28Z010.datum473.exponent Elkies28.K28Z010.datum474.exponent Elkies28.K28Z010.datum475.exponent
    Elkies28.K28Z010.datum473.root Elkies28.K28Z010.datum474.root Elkies28.K28Z010.datum475.root
    57890 57891 57892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum473 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum473 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum473 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum474 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum474 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum474 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum475 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum475 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum475 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143287) =
      [(57890, 2), (57891, 2), (57892, 2)])

/-- Fully split scalar CSR row 143288, above 720497. -/
theorem row_143288 : ordinaryPi (FullData.A.row (143288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720497) := ⟨Elkies28.K28Z010.datum477.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143288 : Fin 149155) 720497
    Elkies28.K28Z010.datum477.translatedRoot Elkies28.K28Z010.datum478.translatedRoot Elkies28.K28Z010.datum479.translatedRoot
    Elkies28.K28Z010.datum477.exponent Elkies28.K28Z010.datum478.exponent Elkies28.K28Z010.datum479.exponent
    Elkies28.K28Z010.datum477.root Elkies28.K28Z010.datum478.root Elkies28.K28Z010.datum479.root
    57894 57895 57896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum477 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum477 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum477 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum478 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum478 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum478 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum479 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum479 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum479 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143288) =
      [(57894, 2), (57895, 2), (57896, 2)])

/-- Fully split scalar CSR row 143289, above 720619. -/
theorem row_143289 : ordinaryPi (FullData.A.row (143289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720619) := ⟨Elkies28.K28Z010.datum485.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143289 : Fin 149155) 720619
    Elkies28.K28Z010.datum485.translatedRoot Elkies28.K28Z010.datum486.translatedRoot Elkies28.K28Z010.datum487.translatedRoot
    Elkies28.K28Z010.datum485.exponent Elkies28.K28Z010.datum486.exponent Elkies28.K28Z010.datum487.exponent
    Elkies28.K28Z010.datum485.root Elkies28.K28Z010.datum486.root Elkies28.K28Z010.datum487.root
    57902 57903 57904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum485 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum485 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum485 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum486 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum486 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum486 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum487 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum487 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum487 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143289) =
      [(57902, 2), (57903, 2), (57904, 2)])

/-- Fully split scalar CSR row 143290, above 720703. -/
theorem row_143290 : ordinaryPi (FullData.A.row (143290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720703) := ⟨Elkies28.K28Z010.datum492.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143290 : Fin 149155) 720703
    Elkies28.K28Z010.datum492.translatedRoot Elkies28.K28Z010.datum493.translatedRoot Elkies28.K28Z010.datum494.translatedRoot
    Elkies28.K28Z010.datum492.exponent Elkies28.K28Z010.datum493.exponent Elkies28.K28Z010.datum494.exponent
    Elkies28.K28Z010.datum492.root Elkies28.K28Z010.datum493.root Elkies28.K28Z010.datum494.root
    57909 57910 57911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum492 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum492 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum492 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum493 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum493 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum493 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum494 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum494 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum494 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143290) =
      [(57909, 2), (57910, 2), (57911, 2)])

/-- Fully split scalar CSR row 143291, above 720763. -/
theorem row_143291 : ordinaryPi (FullData.A.row (143291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720763) := ⟨Elkies28.K28Z010.datum495.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143291 : Fin 149155) 720763
    Elkies28.K28Z010.datum495.translatedRoot Elkies28.K28Z010.datum496.translatedRoot Elkies28.K28Z010.datum497.translatedRoot
    Elkies28.K28Z010.datum495.exponent Elkies28.K28Z010.datum496.exponent Elkies28.K28Z010.datum497.exponent
    Elkies28.K28Z010.datum495.root Elkies28.K28Z010.datum496.root Elkies28.K28Z010.datum497.root
    57912 57913 57914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum495 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum495 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum495 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum496 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum496 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum496 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum497 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum497 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum497 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143291) =
      [(57912, 2), (57913, 2), (57914, 2)])

/-- Fully split scalar CSR row 143292, above 720767. -/
theorem row_143292 : ordinaryPi (FullData.A.row (143292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720767) := ⟨Elkies28.K28Z010.datum498.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143292 : Fin 149155) 720767
    Elkies28.K28Z010.datum498.translatedRoot Elkies28.K28Z010.datum499.translatedRoot Elkies28.K28Z010.datum500.translatedRoot
    Elkies28.K28Z010.datum498.exponent Elkies28.K28Z010.datum499.exponent Elkies28.K28Z010.datum500.exponent
    Elkies28.K28Z010.datum498.root Elkies28.K28Z010.datum499.root Elkies28.K28Z010.datum500.root
    57915 57916 57917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum498 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum498 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum498 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum499 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum499 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum499 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum500 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum500 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum500 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143292) =
      [(57915, 2), (57916, 2), (57917, 2)])

/-- Fully split scalar CSR row 143293, above 720971. -/
theorem row_143293 : ordinaryPi (FullData.A.row (143293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720971) := ⟨Elkies28.K28Z010.datum510.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143293 : Fin 149155) 720971
    Elkies28.K28Z010.datum510.translatedRoot Elkies28.K28Z010.datum511.translatedRoot Elkies28.K28Z010.datum512.translatedRoot
    Elkies28.K28Z010.datum510.exponent Elkies28.K28Z010.datum511.exponent Elkies28.K28Z010.datum512.exponent
    Elkies28.K28Z010.datum510.root Elkies28.K28Z010.datum511.root Elkies28.K28Z010.datum512.root
    57927 57928 57929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum510 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum510 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum510 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum511 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum511 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum511 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum512 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum512 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum512 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143293) =
      [(57927, 2), (57928, 2), (57929, 2)])

/-- Fully split scalar CSR row 143294, above 720983. -/
theorem row_143294 : ordinaryPi (FullData.A.row (143294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720983) := ⟨Elkies28.K28Z010.datum513.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143294 : Fin 149155) 720983
    Elkies28.K28Z010.datum513.translatedRoot Elkies28.K28Z010.datum514.translatedRoot Elkies28.K28Z010.datum515.translatedRoot
    Elkies28.K28Z010.datum513.exponent Elkies28.K28Z010.datum514.exponent Elkies28.K28Z010.datum515.exponent
    Elkies28.K28Z010.datum513.root Elkies28.K28Z010.datum514.root Elkies28.K28Z010.datum515.root
    57930 57931 57932
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum513 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum513 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum513 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum514 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum514 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum514 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum515 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum515 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum515 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57932, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143294) =
      [(57930, 2), (57931, 2), (57932, 2)])

/-- Fully split scalar CSR row 143295, above 720991. -/
theorem row_143295 : ordinaryPi (FullData.A.row (143295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 720991) := ⟨Elkies28.K28Z010.datum516.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143295 : Fin 149155) 720991
    Elkies28.K28Z010.datum516.translatedRoot Elkies28.K28Z010.datum517.translatedRoot Elkies28.K28Z010.datum518.translatedRoot
    Elkies28.K28Z010.datum516.exponent Elkies28.K28Z010.datum517.exponent Elkies28.K28Z010.datum518.exponent
    Elkies28.K28Z010.datum516.root Elkies28.K28Z010.datum517.root Elkies28.K28Z010.datum518.root
    57933 57934 57935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum516 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum516 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum516 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum517 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum517 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum517 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum518 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum518 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum518 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143295) =
      [(57933, 2), (57934, 2), (57935, 2)])

/-- Fully split scalar CSR row 143296, above 721199. -/
theorem row_143296 : ordinaryPi (FullData.A.row (143296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 721199) := ⟨Elkies28.K28Z010.datum531.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143296 : Fin 149155) 721199
    Elkies28.K28Z010.datum531.translatedRoot Elkies28.K28Z010.datum532.translatedRoot Elkies28.K28Z010.datum533.translatedRoot
    Elkies28.K28Z010.datum531.exponent Elkies28.K28Z010.datum532.exponent Elkies28.K28Z010.datum533.exponent
    Elkies28.K28Z010.datum531.root Elkies28.K28Z010.datum532.root Elkies28.K28Z010.datum533.root
    57948 57949 57950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum531 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum531 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum531 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum532 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum532 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum532 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum533 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum533 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum533 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143296) =
      [(57948, 2), (57949, 2), (57950, 2)])

/-- Fully split scalar CSR row 143297, above 721213. -/
theorem row_143297 : ordinaryPi (FullData.A.row (143297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 721213) := ⟨Elkies28.K28Z010.datum535.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143297 : Fin 149155) 721213
    Elkies28.K28Z010.datum535.translatedRoot Elkies28.K28Z010.datum536.translatedRoot Elkies28.K28Z010.datum537.translatedRoot
    Elkies28.K28Z010.datum535.exponent Elkies28.K28Z010.datum536.exponent Elkies28.K28Z010.datum537.exponent
    Elkies28.K28Z010.datum535.root Elkies28.K28Z010.datum536.root Elkies28.K28Z010.datum537.root
    57952 57953 57954
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum535 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum535 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum535 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum536 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum536 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum536 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum537 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum537 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum537 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57954, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143297) =
      [(57952, 2), (57953, 2), (57954, 2)])

/-- Fully split scalar CSR row 143298, above 721397. -/
theorem row_143298 : ordinaryPi (FullData.A.row (143298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 721397) := ⟨Elkies28.K28Z010.datum547.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143298 : Fin 149155) 721397
    Elkies28.K28Z010.datum547.translatedRoot Elkies28.K28Z010.datum548.translatedRoot Elkies28.K28Z010.datum549.translatedRoot
    Elkies28.K28Z010.datum547.exponent Elkies28.K28Z010.datum548.exponent Elkies28.K28Z010.datum549.exponent
    Elkies28.K28Z010.datum547.root Elkies28.K28Z010.datum548.root Elkies28.K28Z010.datum549.root
    57964 57965 57966
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum547 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum547 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum547 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum548 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum548 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum548 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum549 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum549 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum549 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57966, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143298) =
      [(57964, 2), (57965, 2), (57966, 2)])

/-- Fully split scalar CSR row 143299, above 721499. -/
theorem row_143299 : ordinaryPi (FullData.A.row (143299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 721499) := ⟨Elkies28.K28Z010.datum552.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143299 : Fin 149155) 721499
    Elkies28.K28Z010.datum552.translatedRoot Elkies28.K28Z010.datum553.translatedRoot Elkies28.K28Z010.datum554.translatedRoot
    Elkies28.K28Z010.datum552.exponent Elkies28.K28Z010.datum553.exponent Elkies28.K28Z010.datum554.exponent
    Elkies28.K28Z010.datum552.root Elkies28.K28Z010.datum553.root Elkies28.K28Z010.datum554.root
    57969 57970 57971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum552 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum552 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum552 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum553 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum553 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum553 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum554 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum554 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum554 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143299) =
      [(57969, 2), (57970, 2), (57971, 2)])

/-- Fully split scalar CSR row 143300, above 721571. -/
theorem row_143300 : ordinaryPi (FullData.A.row (143300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 721571) := ⟨Elkies28.K28Z010.datum555.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143300 : Fin 149155) 721571
    Elkies28.K28Z010.datum555.translatedRoot Elkies28.K28Z010.datum556.translatedRoot Elkies28.K28Z010.datum557.translatedRoot
    Elkies28.K28Z010.datum555.exponent Elkies28.K28Z010.datum556.exponent Elkies28.K28Z010.datum557.exponent
    Elkies28.K28Z010.datum555.root Elkies28.K28Z010.datum556.root Elkies28.K28Z010.datum557.root
    57972 57973 57974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum555 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum555 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum555 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum556 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum556 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum556 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum557 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum557 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum557 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143300) =
      [(57972, 2), (57973, 2), (57974, 2)])

/-- Fully split scalar CSR row 143301, above 721613. -/
theorem row_143301 : ordinaryPi (FullData.A.row (143301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 721613) := ⟨Elkies28.K28Z010.datum560.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143301 : Fin 149155) 721613
    Elkies28.K28Z010.datum560.translatedRoot Elkies28.K28Z010.datum561.translatedRoot Elkies28.K28Z010.datum562.translatedRoot
    Elkies28.K28Z010.datum560.exponent Elkies28.K28Z010.datum561.exponent Elkies28.K28Z010.datum562.exponent
    Elkies28.K28Z010.datum560.root Elkies28.K28Z010.datum561.root Elkies28.K28Z010.datum562.root
    57977 57978 57979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum560 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum560 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum560 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum561 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum561 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum561 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum562 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum562 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum562 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143301) =
      [(57977, 2), (57978, 2), (57979, 2)])

/-- Fully split scalar CSR row 143302, above 721687. -/
theorem row_143302 : ordinaryPi (FullData.A.row (143302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 721687) := ⟨Elkies28.K28Z010.datum565.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143302 : Fin 149155) 721687
    Elkies28.K28Z010.datum565.translatedRoot Elkies28.K28Z010.datum566.translatedRoot Elkies28.K28Z010.datum567.translatedRoot
    Elkies28.K28Z010.datum565.exponent Elkies28.K28Z010.datum566.exponent Elkies28.K28Z010.datum567.exponent
    Elkies28.K28Z010.datum565.root Elkies28.K28Z010.datum566.root Elkies28.K28Z010.datum567.root
    57982 57983 57984
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum565 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum565 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum565 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum566 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum566 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum566 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum566 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum566 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum567 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum567 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum567 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57984, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143302) =
      [(57982, 2), (57983, 2), (57984, 2)])

/-- Fully split scalar CSR row 143303, above 721843. -/
theorem row_143303 : ordinaryPi (FullData.A.row (143303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 721843) := ⟨Elkies28.K28Z010.datum571.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143303 : Fin 149155) 721843
    Elkies28.K28Z010.datum571.translatedRoot Elkies28.K28Z010.datum572.translatedRoot Elkies28.K28Z010.datum573.translatedRoot
    Elkies28.K28Z010.datum571.exponent Elkies28.K28Z010.datum572.exponent Elkies28.K28Z010.datum573.exponent
    Elkies28.K28Z010.datum571.root Elkies28.K28Z010.datum572.root Elkies28.K28Z010.datum573.root
    57988 57989 57990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum571 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum571 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum571 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum572 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum572 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum572 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum573 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum573 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum573 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143303) =
      [(57988, 2), (57989, 2), (57990, 2)])

/-- Fully split scalar CSR row 143304, above 721909. -/
theorem row_143304 : ordinaryPi (FullData.A.row (143304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 721909) := ⟨Elkies28.K28Z010.datum575.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143304 : Fin 149155) 721909
    Elkies28.K28Z010.datum575.translatedRoot Elkies28.K28Z010.datum576.translatedRoot Elkies28.K28Z010.datum577.translatedRoot
    Elkies28.K28Z010.datum575.exponent Elkies28.K28Z010.datum576.exponent Elkies28.K28Z010.datum577.exponent
    Elkies28.K28Z010.datum575.root Elkies28.K28Z010.datum576.root Elkies28.K28Z010.datum577.root
    57992 57993 57994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum575 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum575 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum575 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum576 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum576 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum576 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum577 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum577 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum577 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143304) =
      [(57992, 2), (57993, 2), (57994, 2)])

/-- Fully split scalar CSR row 143305, above 722047. -/
theorem row_143305 : ordinaryPi (FullData.A.row (143305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 722047) := ⟨Elkies28.K28Z010.datum580.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143305 : Fin 149155) 722047
    Elkies28.K28Z010.datum580.translatedRoot Elkies28.K28Z010.datum581.translatedRoot Elkies28.K28Z010.datum582.translatedRoot
    Elkies28.K28Z010.datum580.exponent Elkies28.K28Z010.datum581.exponent Elkies28.K28Z010.datum582.exponent
    Elkies28.K28Z010.datum580.root Elkies28.K28Z010.datum581.root Elkies28.K28Z010.datum582.root
    57997 57998 57999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum580 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum580 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum580 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum581 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum581 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum581 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum582 ∈ Elkies28.K28C289.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum582 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum582 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143305) =
      [(57997, 2), (57998, 2), (57999, 2)])

/-- Fully split scalar CSR row 143306, above 722257. -/
theorem row_143306 : ordinaryPi (FullData.A.row (143306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 722257) := ⟨Elkies28.K28Z010.datum592.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143306 : Fin 149155) 722257
    Elkies28.K28Z010.datum592.translatedRoot Elkies28.K28Z010.datum593.translatedRoot Elkies28.K28Z010.datum594.translatedRoot
    Elkies28.K28Z010.datum592.exponent Elkies28.K28Z010.datum593.exponent Elkies28.K28Z010.datum594.exponent
    Elkies28.K28Z010.datum592.root Elkies28.K28Z010.datum593.root Elkies28.K28Z010.datum594.root
    58009 58010 58011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum592 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum592 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum592 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum593 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum593 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum593 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum594 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum594 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum594 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143306) =
      [(58009, 2), (58010, 2), (58011, 2)])

/-- Fully split scalar CSR row 143307, above 722353. -/
theorem row_143307 : ordinaryPi (FullData.A.row (143307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 722353) := ⟨Elkies28.K28Z010.datum600.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143307 : Fin 149155) 722353
    Elkies28.K28Z010.datum600.translatedRoot Elkies28.K28Z010.datum601.translatedRoot Elkies28.K28Z010.datum602.translatedRoot
    Elkies28.K28Z010.datum600.exponent Elkies28.K28Z010.datum601.exponent Elkies28.K28Z010.datum602.exponent
    Elkies28.K28Z010.datum600.root Elkies28.K28Z010.datum601.root Elkies28.K28Z010.datum602.root
    58017 58018 58019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum600 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum600 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum600 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum601 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum601 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum601 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum602 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum602 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum602 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143307) =
      [(58017, 2), (58018, 2), (58019, 2)])

/-- Fully split scalar CSR row 143308, above 722509. -/
theorem row_143308 : ordinaryPi (FullData.A.row (143308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 722509) := ⟨Elkies28.K28Z010.datum609.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143308 : Fin 149155) 722509
    Elkies28.K28Z010.datum609.translatedRoot Elkies28.K28Z010.datum610.translatedRoot Elkies28.K28Z010.datum611.translatedRoot
    Elkies28.K28Z010.datum609.exponent Elkies28.K28Z010.datum610.exponent Elkies28.K28Z010.datum611.exponent
    Elkies28.K28Z010.datum609.root Elkies28.K28Z010.datum610.root Elkies28.K28Z010.datum611.root
    58026 58027 58028
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum609 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum609 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum609 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum610 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum610 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum610 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum611 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum611 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum611 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58028, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143308) =
      [(58026, 2), (58027, 2), (58028, 2)])

/-- Fully split scalar CSR row 143309, above 722599. -/
theorem row_143309 : ordinaryPi (FullData.A.row (143309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 722599) := ⟨Elkies28.K28Z010.datum615.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143309 : Fin 149155) 722599
    Elkies28.K28Z010.datum615.translatedRoot Elkies28.K28Z010.datum616.translatedRoot Elkies28.K28Z010.datum617.translatedRoot
    Elkies28.K28Z010.datum615.exponent Elkies28.K28Z010.datum616.exponent Elkies28.K28Z010.datum617.exponent
    Elkies28.K28Z010.datum615.root Elkies28.K28Z010.datum616.root Elkies28.K28Z010.datum617.root
    58032 58033 58034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum615 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum615 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum615 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum616 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum616 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum616 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum617 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum617 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum617 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143309) =
      [(58032, 2), (58033, 2), (58034, 2)])

/-- Fully split scalar CSR row 143310, above 722611. -/
theorem row_143310 : ordinaryPi (FullData.A.row (143310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 722611) := ⟨Elkies28.K28Z010.datum618.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143310 : Fin 149155) 722611
    Elkies28.K28Z010.datum618.translatedRoot Elkies28.K28Z010.datum619.translatedRoot Elkies28.K28Z010.datum620.translatedRoot
    Elkies28.K28Z010.datum618.exponent Elkies28.K28Z010.datum619.exponent Elkies28.K28Z010.datum620.exponent
    Elkies28.K28Z010.datum618.root Elkies28.K28Z010.datum619.root Elkies28.K28Z010.datum620.root
    58035 58036 58037
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum618 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum618 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum618 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum619 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum619 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum619 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum620 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum620 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum620 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58037, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143310) =
      [(58035, 2), (58036, 2), (58037, 2)])

/-- Fully split scalar CSR row 143311, above 722713. -/
theorem row_143311 : ordinaryPi (FullData.A.row (143311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 722713) := ⟨Elkies28.K28Z010.datum622.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143311 : Fin 149155) 722713
    Elkies28.K28Z010.datum622.translatedRoot Elkies28.K28Z010.datum623.translatedRoot Elkies28.K28Z010.datum624.translatedRoot
    Elkies28.K28Z010.datum622.exponent Elkies28.K28Z010.datum623.exponent Elkies28.K28Z010.datum624.exponent
    Elkies28.K28Z010.datum622.root Elkies28.K28Z010.datum623.root Elkies28.K28Z010.datum624.root
    58039 58040 58041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum622 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum622 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum622 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum623 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum623 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum623 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum624 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum624 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum624 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143311) =
      [(58039, 2), (58040, 2), (58041, 2)])

/-- Fully split scalar CSR row 143312, above 722737. -/
theorem row_143312 : ordinaryPi (FullData.A.row (143312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 722737) := ⟨Elkies28.K28Z010.datum625.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143312 : Fin 149155) 722737
    Elkies28.K28Z010.datum625.translatedRoot Elkies28.K28Z010.datum626.translatedRoot Elkies28.K28Z010.datum627.translatedRoot
    Elkies28.K28Z010.datum625.exponent Elkies28.K28Z010.datum626.exponent Elkies28.K28Z010.datum627.exponent
    Elkies28.K28Z010.datum625.root Elkies28.K28Z010.datum626.root Elkies28.K28Z010.datum627.root
    58042 58043 58044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum625 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum625 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum625 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum626 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum626 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum626 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum627 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum627 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum627 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143312) =
      [(58042, 2), (58043, 2), (58044, 2)])

/-- Fully split scalar CSR row 143313, above 722807. -/
theorem row_143313 : ordinaryPi (FullData.A.row (143313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 722807) := ⟨Elkies28.K28Z010.datum631.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143313 : Fin 149155) 722807
    Elkies28.K28Z010.datum631.translatedRoot Elkies28.K28Z010.datum632.translatedRoot Elkies28.K28Z010.datum633.translatedRoot
    Elkies28.K28Z010.datum631.exponent Elkies28.K28Z010.datum632.exponent Elkies28.K28Z010.datum633.exponent
    Elkies28.K28Z010.datum631.root Elkies28.K28Z010.datum632.root Elkies28.K28Z010.datum633.root
    58048 58049 58050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum631 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum631 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum631 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum632 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum632 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum632 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum633 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum633 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum633 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143313) =
      [(58048, 2), (58049, 2), (58050, 2)])

/-- Fully split scalar CSR row 143314, above 723053. -/
theorem row_143314 : ordinaryPi (FullData.A.row (143314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 723053) := ⟨Elkies28.K28Z010.datum644.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143314 : Fin 149155) 723053
    Elkies28.K28Z010.datum644.translatedRoot Elkies28.K28Z010.datum645.translatedRoot Elkies28.K28Z010.datum646.translatedRoot
    Elkies28.K28Z010.datum644.exponent Elkies28.K28Z010.datum645.exponent Elkies28.K28Z010.datum646.exponent
    Elkies28.K28Z010.datum644.root Elkies28.K28Z010.datum645.root Elkies28.K28Z010.datum646.root
    58061 58062 58063
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum644 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum644 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum644 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum645 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum645 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum645 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum646 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum646 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum646 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58063, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143314) =
      [(58061, 2), (58062, 2), (58063, 2)])

/-- Fully split scalar CSR row 143315, above 723119. -/
theorem row_143315 : ordinaryPi (FullData.A.row (143315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 723119) := ⟨Elkies28.K28Z010.datum652.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143315 : Fin 149155) 723119
    Elkies28.K28Z010.datum652.translatedRoot Elkies28.K28Z010.datum653.translatedRoot Elkies28.K28Z010.datum654.translatedRoot
    Elkies28.K28Z010.datum652.exponent Elkies28.K28Z010.datum653.exponent Elkies28.K28Z010.datum654.exponent
    Elkies28.K28Z010.datum652.root Elkies28.K28Z010.datum653.root Elkies28.K28Z010.datum654.root
    58069 58070 58071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum652 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum652 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum652 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum653 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum653 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum653 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum654 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum654 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum654 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143315) =
      [(58069, 2), (58070, 2), (58071, 2)])

/-- Fully split scalar CSR row 143316, above 723169. -/
theorem row_143316 : ordinaryPi (FullData.A.row (143316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 723169) := ⟨Elkies28.K28Z010.datum657.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143316 : Fin 149155) 723169
    Elkies28.K28Z010.datum657.translatedRoot Elkies28.K28Z010.datum658.translatedRoot Elkies28.K28Z010.datum659.translatedRoot
    Elkies28.K28Z010.datum657.exponent Elkies28.K28Z010.datum658.exponent Elkies28.K28Z010.datum659.exponent
    Elkies28.K28Z010.datum657.root Elkies28.K28Z010.datum658.root Elkies28.K28Z010.datum659.root
    58074 58075 58076
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum657 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum657 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum657 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum658 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum658 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum658 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum659 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum659 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum659 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58076, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143316) =
      [(58074, 2), (58075, 2), (58076, 2)])

/-- Fully split scalar CSR row 143317, above 723227. -/
theorem row_143317 : ordinaryPi (FullData.A.row (143317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 723227) := ⟨Elkies28.K28Z010.datum660.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143317 : Fin 149155) 723227
    Elkies28.K28Z010.datum660.translatedRoot Elkies28.K28Z010.datum661.translatedRoot Elkies28.K28Z010.datum662.translatedRoot
    Elkies28.K28Z010.datum660.exponent Elkies28.K28Z010.datum661.exponent Elkies28.K28Z010.datum662.exponent
    Elkies28.K28Z010.datum660.root Elkies28.K28Z010.datum661.root Elkies28.K28Z010.datum662.root
    58077 58078 58079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum660 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum660 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum660 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum661 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum661 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum661 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum662 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum662 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum662 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143317) =
      [(58077, 2), (58078, 2), (58079, 2)])

/-- Fully split scalar CSR row 143318, above 723257. -/
theorem row_143318 : ordinaryPi (FullData.A.row (143318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 723257) := ⟨Elkies28.K28Z010.datum663.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143318 : Fin 149155) 723257
    Elkies28.K28Z010.datum663.translatedRoot Elkies28.K28Z010.datum664.translatedRoot Elkies28.K28Z010.datum665.translatedRoot
    Elkies28.K28Z010.datum663.exponent Elkies28.K28Z010.datum664.exponent Elkies28.K28Z010.datum665.exponent
    Elkies28.K28Z010.datum663.root Elkies28.K28Z010.datum664.root Elkies28.K28Z010.datum665.root
    58080 58081 58082
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum663 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum663 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum663 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum664 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum664 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum664 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum665 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum665 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum665 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58082, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143318) =
      [(58080, 2), (58081, 2), (58082, 2)])

/-- Fully split scalar CSR row 143319, above 723259. -/
theorem row_143319 : ordinaryPi (FullData.A.row (143319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 723259) := ⟨Elkies28.K28Z010.datum666.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143319 : Fin 149155) 723259
    Elkies28.K28Z010.datum666.translatedRoot Elkies28.K28Z010.datum667.translatedRoot Elkies28.K28Z010.datum668.translatedRoot
    Elkies28.K28Z010.datum666.exponent Elkies28.K28Z010.datum667.exponent Elkies28.K28Z010.datum668.exponent
    Elkies28.K28Z010.datum666.root Elkies28.K28Z010.datum667.root Elkies28.K28Z010.datum668.root
    58083 58084 58085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum666 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum666 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum666 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum667 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum667 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum667 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum668 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum668 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum668 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143319) =
      [(58083, 2), (58084, 2), (58085, 2)])

/-- Fully split scalar CSR row 143320, above 723319. -/
theorem row_143320 : ordinaryPi (FullData.A.row (143320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 723319) := ⟨Elkies28.K28Z010.datum671.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143320 : Fin 149155) 723319
    Elkies28.K28Z010.datum671.translatedRoot Elkies28.K28Z010.datum672.translatedRoot Elkies28.K28Z010.datum673.translatedRoot
    Elkies28.K28Z010.datum671.exponent Elkies28.K28Z010.datum672.exponent Elkies28.K28Z010.datum673.exponent
    Elkies28.K28Z010.datum671.root Elkies28.K28Z010.datum672.root Elkies28.K28Z010.datum673.root
    58088 58089 58090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum671 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum671 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum671 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum672 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum672 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum672 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum673 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum673 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum673 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143320) =
      [(58088, 2), (58089, 2), (58090, 2)])

/-- Fully split scalar CSR row 143321, above 723361. -/
theorem row_143321 : ordinaryPi (FullData.A.row (143321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 723361) := ⟨Elkies28.K28Z010.datum675.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143321 : Fin 149155) 723361
    Elkies28.K28Z010.datum675.translatedRoot Elkies28.K28Z010.datum676.translatedRoot Elkies28.K28Z010.datum677.translatedRoot
    Elkies28.K28Z010.datum675.exponent Elkies28.K28Z010.datum676.exponent Elkies28.K28Z010.datum677.exponent
    Elkies28.K28Z010.datum675.root Elkies28.K28Z010.datum676.root Elkies28.K28Z010.datum677.root
    58092 58093 58094
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum675 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum675 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum675 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum676 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum676 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum676 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum677 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum677 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum677 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58094, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143321) =
      [(58092, 2), (58093, 2), (58094, 2)])

/-- Fully split scalar CSR row 143322, above 723553. -/
theorem row_143322 : ordinaryPi (FullData.A.row (143322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 723553) := ⟨Elkies28.K28Z010.datum687.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143322 : Fin 149155) 723553
    Elkies28.K28Z010.datum687.translatedRoot Elkies28.K28Z010.datum688.translatedRoot Elkies28.K28Z010.datum689.translatedRoot
    Elkies28.K28Z010.datum687.exponent Elkies28.K28Z010.datum688.exponent Elkies28.K28Z010.datum689.exponent
    Elkies28.K28Z010.datum687.root Elkies28.K28Z010.datum688.root Elkies28.K28Z010.datum689.root
    58104 58105 58106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum687 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum687 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum687 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum688 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum688 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum688 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum689 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum689 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum689 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143322) =
      [(58104, 2), (58105, 2), (58106, 2)])

/-- Fully split scalar CSR row 143323, above 723727. -/
theorem row_143323 : ordinaryPi (FullData.A.row (143323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 723727) := ⟨Elkies28.K28Z010.datum695.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143323 : Fin 149155) 723727
    Elkies28.K28Z010.datum695.translatedRoot Elkies28.K28Z010.datum696.translatedRoot Elkies28.K28Z010.datum697.translatedRoot
    Elkies28.K28Z010.datum695.exponent Elkies28.K28Z010.datum696.exponent Elkies28.K28Z010.datum697.exponent
    Elkies28.K28Z010.datum695.root Elkies28.K28Z010.datum696.root Elkies28.K28Z010.datum697.root
    58112 58113 58114
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum695 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum695 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum695 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum696 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum696 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum696 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum697 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum697 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum697 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58114, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143323) =
      [(58112, 2), (58113, 2), (58114, 2)])

/-- Fully split scalar CSR row 143324, above 724021. -/
theorem row_143324 : ordinaryPi (FullData.A.row (143324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724021) := ⟨Elkies28.K28Z010.datum714.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143324 : Fin 149155) 724021
    Elkies28.K28Z010.datum714.translatedRoot Elkies28.K28Z010.datum715.translatedRoot Elkies28.K28Z010.datum716.translatedRoot
    Elkies28.K28Z010.datum714.exponent Elkies28.K28Z010.datum715.exponent Elkies28.K28Z010.datum716.exponent
    Elkies28.K28Z010.datum714.root Elkies28.K28Z010.datum715.root Elkies28.K28Z010.datum716.root
    58131 58132 58133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum714 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum714 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum714 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum715 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum715 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum715 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum716 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum716 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum716 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143324) =
      [(58131, 2), (58132, 2), (58133, 2)])

/-- Fully split scalar CSR row 143325, above 724153. -/
theorem row_143325 : ordinaryPi (FullData.A.row (143325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724153) := ⟨Elkies28.K28Z010.datum720.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143325 : Fin 149155) 724153
    Elkies28.K28Z010.datum720.translatedRoot Elkies28.K28Z010.datum721.translatedRoot Elkies28.K28Z010.datum722.translatedRoot
    Elkies28.K28Z010.datum720.exponent Elkies28.K28Z010.datum721.exponent Elkies28.K28Z010.datum722.exponent
    Elkies28.K28Z010.datum720.root Elkies28.K28Z010.datum721.root Elkies28.K28Z010.datum722.root
    58137 58138 58139
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum720 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum720 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum720 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum721 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum721 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum721 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum722 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum722 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum722 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58139, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143325) =
      [(58137, 2), (58138, 2), (58139, 2)])

/-- Fully split scalar CSR row 143326, above 724219. -/
theorem row_143326 : ordinaryPi (FullData.A.row (143326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724219) := ⟨Elkies28.K28Z010.datum725.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143326 : Fin 149155) 724219
    Elkies28.K28Z010.datum725.translatedRoot Elkies28.K28Z010.datum726.translatedRoot Elkies28.K28Z010.datum727.translatedRoot
    Elkies28.K28Z010.datum725.exponent Elkies28.K28Z010.datum726.exponent Elkies28.K28Z010.datum727.exponent
    Elkies28.K28Z010.datum725.root Elkies28.K28Z010.datum726.root Elkies28.K28Z010.datum727.root
    58142 58143 58144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum725 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum725 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum725 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum726 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum726 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum726 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum727 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum727 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum727 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143326) =
      [(58142, 2), (58143, 2), (58144, 2)])

/-- Fully split scalar CSR row 143327, above 724291. -/
theorem row_143327 : ordinaryPi (FullData.A.row (143327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724291) := ⟨Elkies28.K28Z010.datum729.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143327 : Fin 149155) 724291
    Elkies28.K28Z010.datum729.translatedRoot Elkies28.K28Z010.datum730.translatedRoot Elkies28.K28Z010.datum731.translatedRoot
    Elkies28.K28Z010.datum729.exponent Elkies28.K28Z010.datum730.exponent Elkies28.K28Z010.datum731.exponent
    Elkies28.K28Z010.datum729.root Elkies28.K28Z010.datum730.root Elkies28.K28Z010.datum731.root
    58146 58147 58148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum729 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum729 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum729 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum730 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum730 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum730 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum731 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum731 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum731 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143327) =
      [(58146, 2), (58147, 2), (58148, 2)])

/-- Fully split scalar CSR row 143328, above 724459. -/
theorem row_143328 : ordinaryPi (FullData.A.row (143328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724459) := ⟨Elkies28.K28Z010.datum736.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143328 : Fin 149155) 724459
    Elkies28.K28Z010.datum736.translatedRoot Elkies28.K28Z010.datum737.translatedRoot Elkies28.K28Z010.datum738.translatedRoot
    Elkies28.K28Z010.datum736.exponent Elkies28.K28Z010.datum737.exponent Elkies28.K28Z010.datum738.exponent
    Elkies28.K28Z010.datum736.root Elkies28.K28Z010.datum737.root Elkies28.K28Z010.datum738.root
    58153 58154 58155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum736 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum736 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum736 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum737 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum737 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum737 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum738 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum738 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum738 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143328) =
      [(58153, 2), (58154, 2), (58155, 2)])

/-- Fully split scalar CSR row 143329, above 724469. -/
theorem row_143329 : ordinaryPi (FullData.A.row (143329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724469) := ⟨Elkies28.K28Z010.datum739.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143329 : Fin 149155) 724469
    Elkies28.K28Z010.datum739.translatedRoot Elkies28.K28Z010.datum740.translatedRoot Elkies28.K28Z010.datum741.translatedRoot
    Elkies28.K28Z010.datum739.exponent Elkies28.K28Z010.datum740.exponent Elkies28.K28Z010.datum741.exponent
    Elkies28.K28Z010.datum739.root Elkies28.K28Z010.datum740.root Elkies28.K28Z010.datum741.root
    58156 58157 58158
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum739 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum739 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum739 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum739 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum739 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum740 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum740 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum740 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum741 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum741 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum741 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58158, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143329) =
      [(58156, 2), (58157, 2), (58158, 2)])

/-- Fully split scalar CSR row 143330, above 724513. -/
theorem row_143330 : ordinaryPi (FullData.A.row (143330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724513) := ⟨Elkies28.K28Z010.datum743.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143330 : Fin 149155) 724513
    Elkies28.K28Z010.datum743.translatedRoot Elkies28.K28Z010.datum744.translatedRoot Elkies28.K28Z010.datum745.translatedRoot
    Elkies28.K28Z010.datum743.exponent Elkies28.K28Z010.datum744.exponent Elkies28.K28Z010.datum745.exponent
    Elkies28.K28Z010.datum743.root Elkies28.K28Z010.datum744.root Elkies28.K28Z010.datum745.root
    58160 58161 58162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum743 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum743 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum743 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum744 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum744 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum744 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum745 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum745 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum745 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143330) =
      [(58160, 2), (58161, 2), (58162, 2)])

/-- Fully split scalar CSR row 143331, above 724621. -/
theorem row_143331 : ordinaryPi (FullData.A.row (143331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724621) := ⟨Elkies28.K28Z010.datum753.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143331 : Fin 149155) 724621
    Elkies28.K28Z010.datum753.translatedRoot Elkies28.K28Z010.datum754.translatedRoot Elkies28.K28Z010.datum755.translatedRoot
    Elkies28.K28Z010.datum753.exponent Elkies28.K28Z010.datum754.exponent Elkies28.K28Z010.datum755.exponent
    Elkies28.K28Z010.datum753.root Elkies28.K28Z010.datum754.root Elkies28.K28Z010.datum755.root
    58170 58171 58172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum753 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum753 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum753 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum754 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum754 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum754 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum755 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum755 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum755 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143331) =
      [(58170, 2), (58171, 2), (58172, 2)])

/-- Fully split scalar CSR row 143332, above 724721. -/
theorem row_143332 : ordinaryPi (FullData.A.row (143332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724721) := ⟨Elkies28.K28Z010.datum761.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143332 : Fin 149155) 724721
    Elkies28.K28Z010.datum761.translatedRoot Elkies28.K28Z010.datum762.translatedRoot Elkies28.K28Z010.datum763.translatedRoot
    Elkies28.K28Z010.datum761.exponent Elkies28.K28Z010.datum762.exponent Elkies28.K28Z010.datum763.exponent
    Elkies28.K28Z010.datum761.root Elkies28.K28Z010.datum762.root Elkies28.K28Z010.datum763.root
    58178 58179 58180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum761 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum761 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum761 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum762 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum762 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum762 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum763 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum763 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum763 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143332) =
      [(58178, 2), (58179, 2), (58180, 2)])

/-- Fully split scalar CSR row 143333, above 724747. -/
theorem row_143333 : ordinaryPi (FullData.A.row (143333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724747) := ⟨Elkies28.K28Z010.datum766.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143333 : Fin 149155) 724747
    Elkies28.K28Z010.datum766.translatedRoot Elkies28.K28Z010.datum767.translatedRoot Elkies28.K28Z010.datum768.translatedRoot
    Elkies28.K28Z010.datum766.exponent Elkies28.K28Z010.datum767.exponent Elkies28.K28Z010.datum768.exponent
    Elkies28.K28Z010.datum766.root Elkies28.K28Z010.datum767.root Elkies28.K28Z010.datum768.root
    58183 58184 58185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum766 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum766 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum766 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum767 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum767 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum767 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum768 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum768 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum768 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143333) =
      [(58183, 2), (58184, 2), (58185, 2)])

/-- Fully split scalar CSR row 143334, above 724777. -/
theorem row_143334 : ordinaryPi (FullData.A.row (143334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724777) := ⟨Elkies28.K28Z010.datum771.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143334 : Fin 149155) 724777
    Elkies28.K28Z010.datum771.translatedRoot Elkies28.K28Z010.datum772.translatedRoot Elkies28.K28Z010.datum773.translatedRoot
    Elkies28.K28Z010.datum771.exponent Elkies28.K28Z010.datum772.exponent Elkies28.K28Z010.datum773.exponent
    Elkies28.K28Z010.datum771.root Elkies28.K28Z010.datum772.root Elkies28.K28Z010.datum773.root
    58188 58189 58190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum771 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum771 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum771 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum772 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum772 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum772 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum773 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum773 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum773 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143334) =
      [(58188, 2), (58189, 2), (58190, 2)])

/-- Fully split scalar CSR row 143335, above 724781. -/
theorem row_143335 : ordinaryPi (FullData.A.row (143335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724781) := ⟨Elkies28.K28Z010.datum774.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143335 : Fin 149155) 724781
    Elkies28.K28Z010.datum774.translatedRoot Elkies28.K28Z010.datum775.translatedRoot Elkies28.K28Z010.datum776.translatedRoot
    Elkies28.K28Z010.datum774.exponent Elkies28.K28Z010.datum775.exponent Elkies28.K28Z010.datum776.exponent
    Elkies28.K28Z010.datum774.root Elkies28.K28Z010.datum775.root Elkies28.K28Z010.datum776.root
    58191 58192 58193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum774 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum774 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum774 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum775 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum775 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum775 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum776 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum776 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum776 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143335) =
      [(58191, 2), (58192, 2), (58193, 2)])

/-- Fully split scalar CSR row 143336, above 724879. -/
theorem row_143336 : ordinaryPi (FullData.A.row (143336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724879) := ⟨Elkies28.K28Z010.datum781.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143336 : Fin 149155) 724879
    Elkies28.K28Z010.datum781.translatedRoot Elkies28.K28Z010.datum782.translatedRoot Elkies28.K28Z010.datum783.translatedRoot
    Elkies28.K28Z010.datum781.exponent Elkies28.K28Z010.datum782.exponent Elkies28.K28Z010.datum783.exponent
    Elkies28.K28Z010.datum781.root Elkies28.K28Z010.datum782.root Elkies28.K28Z010.datum783.root
    58198 58199 58200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum781 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum781 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum781 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum782 ∈ Elkies28.K28C290.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum782 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum782 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum783 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum783 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum783 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143336) =
      [(58198, 2), (58199, 2), (58200, 2)])

/-- Fully split scalar CSR row 143337, above 724993. -/
theorem row_143337 : ordinaryPi (FullData.A.row (143337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 724993) := ⟨Elkies28.K28Z010.datum788.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143337 : Fin 149155) 724993
    Elkies28.K28Z010.datum788.translatedRoot Elkies28.K28Z010.datum789.translatedRoot Elkies28.K28Z010.datum790.translatedRoot
    Elkies28.K28Z010.datum788.exponent Elkies28.K28Z010.datum789.exponent Elkies28.K28Z010.datum790.exponent
    Elkies28.K28Z010.datum788.root Elkies28.K28Z010.datum789.root Elkies28.K28Z010.datum790.root
    58205 58206 58207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum788 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum788 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum788 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum789 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum789 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum789 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum790 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum790 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum790 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143337) =
      [(58205, 2), (58206, 2), (58207, 2)])

/-- Fully split scalar CSR row 143338, above 725147. -/
theorem row_143338 : ordinaryPi (FullData.A.row (143338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 725147) := ⟨Elkies28.K28Z010.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143338 : Fin 149155) 725147
    Elkies28.K28Z010.datum796.translatedRoot Elkies28.K28Z010.datum797.translatedRoot Elkies28.K28Z010.datum798.translatedRoot
    Elkies28.K28Z010.datum796.exponent Elkies28.K28Z010.datum797.exponent Elkies28.K28Z010.datum798.exponent
    Elkies28.K28Z010.datum796.root Elkies28.K28Z010.datum797.root Elkies28.K28Z010.datum798.root
    58213 58214 58215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum796 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum796 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum796 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum797 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum797 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum797 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum798 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum798 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum798 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143338) =
      [(58213, 2), (58214, 2), (58215, 2)])

/-- Fully split scalar CSR row 143339, above 725149. -/
theorem row_143339 : ordinaryPi (FullData.A.row (143339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 725149) := ⟨Elkies28.K28Z010.datum799.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143339 : Fin 149155) 725149
    Elkies28.K28Z010.datum799.translatedRoot Elkies28.K28Z010.datum800.translatedRoot Elkies28.K28Z010.datum801.translatedRoot
    Elkies28.K28Z010.datum799.exponent Elkies28.K28Z010.datum800.exponent Elkies28.K28Z010.datum801.exponent
    Elkies28.K28Z010.datum799.root Elkies28.K28Z010.datum800.root Elkies28.K28Z010.datum801.root
    58216 58217 58218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum799 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum799 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum799 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum800 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum800 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum800 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum801 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum801 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum801 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143339) =
      [(58216, 2), (58217, 2), (58218, 2)])

/-- Fully split scalar CSR row 143340, above 725189. -/
theorem row_143340 : ordinaryPi (FullData.A.row (143340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 725189) := ⟨Elkies28.K28Z010.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143340 : Fin 149155) 725189
    Elkies28.K28Z010.datum803.translatedRoot Elkies28.K28Z010.datum804.translatedRoot Elkies28.K28Z010.datum805.translatedRoot
    Elkies28.K28Z010.datum803.exponent Elkies28.K28Z010.datum804.exponent Elkies28.K28Z010.datum805.exponent
    Elkies28.K28Z010.datum803.root Elkies28.K28Z010.datum804.root Elkies28.K28Z010.datum805.root
    58220 58221 58222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum803 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum803 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum803 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum804 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum804 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum804 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum805 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum805 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum805 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143340) =
      [(58220, 2), (58221, 2), (58222, 2)])

/-- Fully split scalar CSR row 143341, above 725201. -/
theorem row_143341 : ordinaryPi (FullData.A.row (143341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 725201) := ⟨Elkies28.K28Z010.datum806.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143341 : Fin 149155) 725201
    Elkies28.K28Z010.datum806.translatedRoot Elkies28.K28Z010.datum807.translatedRoot Elkies28.K28Z010.datum808.translatedRoot
    Elkies28.K28Z010.datum806.exponent Elkies28.K28Z010.datum807.exponent Elkies28.K28Z010.datum808.exponent
    Elkies28.K28Z010.datum806.root Elkies28.K28Z010.datum807.root Elkies28.K28Z010.datum808.root
    58223 58224 58225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum806 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum806 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum806 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum807 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum807 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum807 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum808 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum808 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum808 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143341) =
      [(58223, 2), (58224, 2), (58225, 2)])

/-- Fully split scalar CSR row 143342, above 725293. -/
theorem row_143342 : ordinaryPi (FullData.A.row (143342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 725293) := ⟨Elkies28.K28Z010.datum811.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143342 : Fin 149155) 725293
    Elkies28.K28Z010.datum811.translatedRoot Elkies28.K28Z010.datum812.translatedRoot Elkies28.K28Z010.datum813.translatedRoot
    Elkies28.K28Z010.datum811.exponent Elkies28.K28Z010.datum812.exponent Elkies28.K28Z010.datum813.exponent
    Elkies28.K28Z010.datum811.root Elkies28.K28Z010.datum812.root Elkies28.K28Z010.datum813.root
    58228 58229 58230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum811 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum811 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum811 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum812 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum812 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum812 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum813 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum813 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum813 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143342) =
      [(58228, 2), (58229, 2), (58230, 2)])

/-- Fully split scalar CSR row 143343, above 725303. -/
theorem row_143343 : ordinaryPi (FullData.A.row (143343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 725303) := ⟨Elkies28.K28Z010.datum814.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143343 : Fin 149155) 725303
    Elkies28.K28Z010.datum814.translatedRoot Elkies28.K28Z010.datum815.translatedRoot Elkies28.K28Z010.datum816.translatedRoot
    Elkies28.K28Z010.datum814.exponent Elkies28.K28Z010.datum815.exponent Elkies28.K28Z010.datum816.exponent
    Elkies28.K28Z010.datum814.root Elkies28.K28Z010.datum815.root Elkies28.K28Z010.datum816.root
    58231 58232 58233
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum814 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum814 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum814 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum815 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum815 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum815 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum816 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum816 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum816 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58233, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143343) =
      [(58231, 2), (58232, 2), (58233, 2)])

/-- Fully split scalar CSR row 143344, above 725341. -/
theorem row_143344 : ordinaryPi (FullData.A.row (143344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 725341) := ⟨Elkies28.K28Z010.datum820.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143344 : Fin 149155) 725341
    Elkies28.K28Z010.datum820.translatedRoot Elkies28.K28Z010.datum821.translatedRoot Elkies28.K28Z010.datum822.translatedRoot
    Elkies28.K28Z010.datum820.exponent Elkies28.K28Z010.datum821.exponent Elkies28.K28Z010.datum822.exponent
    Elkies28.K28Z010.datum820.root Elkies28.K28Z010.datum821.root Elkies28.K28Z010.datum822.root
    58237 58238 58239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum820 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum820 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum820 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum821 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum821 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum821 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum822 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum822 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum822 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143344) =
      [(58237, 2), (58238, 2), (58239, 2)])

/-- Fully split scalar CSR row 143345, above 725537. -/
theorem row_143345 : ordinaryPi (FullData.A.row (143345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 725537) := ⟨Elkies28.K28Z010.datum831.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143345 : Fin 149155) 725537
    Elkies28.K28Z010.datum831.translatedRoot Elkies28.K28Z010.datum832.translatedRoot Elkies28.K28Z010.datum833.translatedRoot
    Elkies28.K28Z010.datum831.exponent Elkies28.K28Z010.datum832.exponent Elkies28.K28Z010.datum833.exponent
    Elkies28.K28Z010.datum831.root Elkies28.K28Z010.datum832.root Elkies28.K28Z010.datum833.root
    58248 58249 58250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum831 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum831 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum831 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum832 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum832 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum832 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum833 ∈ Elkies28.K28C291.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum833 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum833 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨58250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143345) =
      [(58248, 2), (58249, 2), (58250, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
