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
/-- Fully split scalar CSR row 146546, above 982057. -/
theorem row_146546 : ordinaryPi (FullData.A.row (146546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 982057) := ⟨Elkies28.K28Z029.datum776.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146546 : Fin 149155) 982057
    Elkies28.K28Z029.datum776.translatedRoot Elkies28.K28Z029.datum777.translatedRoot Elkies28.K28Z029.datum778.translatedRoot
    Elkies28.K28Z029.datum776.exponent Elkies28.K28Z029.datum777.exponent Elkies28.K28Z029.datum778.exponent
    Elkies28.K28Z029.datum776.root Elkies28.K28Z029.datum777.root Elkies28.K28Z029.datum778.root
    77193 77194 77195
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum776 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum776 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum776 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum777 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum777 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum777 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum778 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum778 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum778 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77195, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146546) =
      [(77193, 2), (77194, 2), (77195, 2)])

/-- Fully split scalar CSR row 146547, above 982061. -/
theorem row_146547 : ordinaryPi (FullData.A.row (146547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 982061) := ⟨Elkies28.K28Z029.datum779.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146547 : Fin 149155) 982061
    Elkies28.K28Z029.datum779.translatedRoot Elkies28.K28Z029.datum780.translatedRoot Elkies28.K28Z029.datum781.translatedRoot
    Elkies28.K28Z029.datum779.exponent Elkies28.K28Z029.datum780.exponent Elkies28.K28Z029.datum781.exponent
    Elkies28.K28Z029.datum779.root Elkies28.K28Z029.datum780.root Elkies28.K28Z029.datum781.root
    77196 77197 77198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum779 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum779 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum779 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum780 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum780 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum780 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum781 ∈ Elkies28.K28C385.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum781 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum781 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146547) =
      [(77196, 2), (77197, 2), (77198, 2)])

/-- Fully split scalar CSR row 146548, above 982271. -/
theorem row_146548 : ordinaryPi (FullData.A.row (146548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 982271) := ⟨Elkies28.K28Z029.datum794.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146548 : Fin 149155) 982271
    Elkies28.K28Z029.datum794.translatedRoot Elkies28.K28Z029.datum795.translatedRoot Elkies28.K28Z029.datum796.translatedRoot
    Elkies28.K28Z029.datum794.exponent Elkies28.K28Z029.datum795.exponent Elkies28.K28Z029.datum796.exponent
    Elkies28.K28Z029.datum794.root Elkies28.K28Z029.datum795.root Elkies28.K28Z029.datum796.root
    77211 77212 77213
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum794 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum794 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum794 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum795 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum795 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum795 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum796 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum796 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum796 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77213, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146548) =
      [(77211, 2), (77212, 2), (77213, 2)])

/-- Fully split scalar CSR row 146549, above 982321. -/
theorem row_146549 : ordinaryPi (FullData.A.row (146549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 982321) := ⟨Elkies28.K28Z029.datum798.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146549 : Fin 149155) 982321
    Elkies28.K28Z029.datum798.translatedRoot Elkies28.K28Z029.datum799.translatedRoot Elkies28.K28Z029.datum800.translatedRoot
    Elkies28.K28Z029.datum798.exponent Elkies28.K28Z029.datum799.exponent Elkies28.K28Z029.datum800.exponent
    Elkies28.K28Z029.datum798.root Elkies28.K28Z029.datum799.root Elkies28.K28Z029.datum800.root
    77215 77216 77217
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum798 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum798 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum798 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum799 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum799 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum799 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum800 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum800 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum800 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77217, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146549) =
      [(77215, 2), (77216, 2), (77217, 2)])

/-- Fully split scalar CSR row 146550, above 982571. -/
theorem row_146550 : ordinaryPi (FullData.A.row (146550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 982571) := ⟨Elkies28.K28Z029.datum808.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146550 : Fin 149155) 982571
    Elkies28.K28Z029.datum808.translatedRoot Elkies28.K28Z029.datum809.translatedRoot Elkies28.K28Z029.datum810.translatedRoot
    Elkies28.K28Z029.datum808.exponent Elkies28.K28Z029.datum809.exponent Elkies28.K28Z029.datum810.exponent
    Elkies28.K28Z029.datum808.root Elkies28.K28Z029.datum809.root Elkies28.K28Z029.datum810.root
    77225 77226 77227
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum808 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum808 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum808 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum809 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum809 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum809 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum810 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum810 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum810 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77227, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146550) =
      [(77225, 2), (77226, 2), (77227, 2)])

/-- Fully split scalar CSR row 146551, above 982633. -/
theorem row_146551 : ordinaryPi (FullData.A.row (146551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 982633) := ⟨Elkies28.K28Z029.datum816.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146551 : Fin 149155) 982633
    Elkies28.K28Z029.datum816.translatedRoot Elkies28.K28Z029.datum817.translatedRoot Elkies28.K28Z029.datum818.translatedRoot
    Elkies28.K28Z029.datum816.exponent Elkies28.K28Z029.datum817.exponent Elkies28.K28Z029.datum818.exponent
    Elkies28.K28Z029.datum816.root Elkies28.K28Z029.datum817.root Elkies28.K28Z029.datum818.root
    77233 77234 77235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum816 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum816 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum816 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum817 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum817 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum817 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum818 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum818 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum818 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146551) =
      [(77233, 2), (77234, 2), (77235, 2)])

/-- Fully split scalar CSR row 146552, above 982643. -/
theorem row_146552 : ordinaryPi (FullData.A.row (146552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 982643) := ⟨Elkies28.K28Z029.datum819.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146552 : Fin 149155) 982643
    Elkies28.K28Z029.datum819.translatedRoot Elkies28.K28Z029.datum820.translatedRoot Elkies28.K28Z029.datum821.translatedRoot
    Elkies28.K28Z029.datum819.exponent Elkies28.K28Z029.datum820.exponent Elkies28.K28Z029.datum821.exponent
    Elkies28.K28Z029.datum819.root Elkies28.K28Z029.datum820.root Elkies28.K28Z029.datum821.root
    77236 77237 77238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum819 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum819 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum819 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum820 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum820 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum820 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum821 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum821 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum821 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146552) =
      [(77236, 2), (77237, 2), (77238, 2)])

/-- Fully split scalar CSR row 146553, above 982693. -/
theorem row_146553 : ordinaryPi (FullData.A.row (146553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 982693) := ⟨Elkies28.K28Z029.datum823.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146553 : Fin 149155) 982693
    Elkies28.K28Z029.datum823.translatedRoot Elkies28.K28Z029.datum824.translatedRoot Elkies28.K28Z029.datum825.translatedRoot
    Elkies28.K28Z029.datum823.exponent Elkies28.K28Z029.datum824.exponent Elkies28.K28Z029.datum825.exponent
    Elkies28.K28Z029.datum823.root Elkies28.K28Z029.datum824.root Elkies28.K28Z029.datum825.root
    77240 77241 77242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum823 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum823 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum823 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum824 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum824 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum824 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum825 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum825 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum825 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146553) =
      [(77240, 2), (77241, 2), (77242, 2)])

/-- Fully split scalar CSR row 146554, above 982777. -/
theorem row_146554 : ordinaryPi (FullData.A.row (146554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 982777) := ⟨Elkies28.K28Z029.datum828.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146554 : Fin 149155) 982777
    Elkies28.K28Z029.datum828.translatedRoot Elkies28.K28Z029.datum829.translatedRoot Elkies28.K28Z029.datum830.translatedRoot
    Elkies28.K28Z029.datum828.exponent Elkies28.K28Z029.datum829.exponent Elkies28.K28Z029.datum830.exponent
    Elkies28.K28Z029.datum828.root Elkies28.K28Z029.datum829.root Elkies28.K28Z029.datum830.root
    77245 77246 77247
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum828 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum828 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum828 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum829 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum829 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum829 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum830 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum830 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum830 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77247, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146554) =
      [(77245, 2), (77246, 2), (77247, 2)])

/-- Fully split scalar CSR row 146555, above 982843. -/
theorem row_146555 : ordinaryPi (FullData.A.row (146555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 982843) := ⟨Elkies28.K28Z029.datum833.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146555 : Fin 149155) 982843
    Elkies28.K28Z029.datum833.translatedRoot Elkies28.K28Z029.datum834.translatedRoot Elkies28.K28Z029.datum835.translatedRoot
    Elkies28.K28Z029.datum833.exponent Elkies28.K28Z029.datum834.exponent Elkies28.K28Z029.datum835.exponent
    Elkies28.K28Z029.datum833.root Elkies28.K28Z029.datum834.root Elkies28.K28Z029.datum835.root
    77250 77251 77252
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum833 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum833 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum833 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum834 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum834 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum834 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum835 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum835 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum835 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77252, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146555) =
      [(77250, 2), (77251, 2), (77252, 2)])

/-- Fully split scalar CSR row 146556, above 982871. -/
theorem row_146556 : ordinaryPi (FullData.A.row (146556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 982871) := ⟨Elkies28.K28Z029.datum838.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146556 : Fin 149155) 982871
    Elkies28.K28Z029.datum838.translatedRoot Elkies28.K28Z029.datum839.translatedRoot Elkies28.K28Z029.datum840.translatedRoot
    Elkies28.K28Z029.datum838.exponent Elkies28.K28Z029.datum839.exponent Elkies28.K28Z029.datum840.exponent
    Elkies28.K28Z029.datum838.root Elkies28.K28Z029.datum839.root Elkies28.K28Z029.datum840.root
    77255 77256 77257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum838 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum838 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum838 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum839 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum839 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum839 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum840 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum840 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum840 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146556) =
      [(77255, 2), (77256, 2), (77257, 2)])

/-- Fully split scalar CSR row 146557, above 982909. -/
theorem row_146557 : ordinaryPi (FullData.A.row (146557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 982909) := ⟨Elkies28.K28Z029.datum842.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146557 : Fin 149155) 982909
    Elkies28.K28Z029.datum842.translatedRoot Elkies28.K28Z029.datum843.translatedRoot Elkies28.K28Z029.datum844.translatedRoot
    Elkies28.K28Z029.datum842.exponent Elkies28.K28Z029.datum843.exponent Elkies28.K28Z029.datum844.exponent
    Elkies28.K28Z029.datum842.root Elkies28.K28Z029.datum843.root Elkies28.K28Z029.datum844.root
    77259 77260 77261
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum842 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum842 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum842 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum843 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum843 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum843 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum844 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum844 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum844 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77261, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146557) =
      [(77259, 2), (77260, 2), (77261, 2)])

/-- Fully split scalar CSR row 146558, above 983123. -/
theorem row_146558 : ordinaryPi (FullData.A.row (146558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983123) := ⟨Elkies28.K28Z029.datum848.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146558 : Fin 149155) 983123
    Elkies28.K28Z029.datum848.translatedRoot Elkies28.K28Z029.datum849.translatedRoot Elkies28.K28Z029.datum850.translatedRoot
    Elkies28.K28Z029.datum848.exponent Elkies28.K28Z029.datum849.exponent Elkies28.K28Z029.datum850.exponent
    Elkies28.K28Z029.datum848.root Elkies28.K28Z029.datum849.root Elkies28.K28Z029.datum850.root
    77265 77266 77267
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum848 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum848 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum848 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum849 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum849 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum849 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum850 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum850 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum850 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77267, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146558) =
      [(77265, 2), (77266, 2), (77267, 2)])

/-- Fully split scalar CSR row 146559, above 983179. -/
theorem row_146559 : ordinaryPi (FullData.A.row (146559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983179) := ⟨Elkies28.K28Z029.datum854.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146559 : Fin 149155) 983179
    Elkies28.K28Z029.datum854.translatedRoot Elkies28.K28Z029.datum855.translatedRoot Elkies28.K28Z029.datum856.translatedRoot
    Elkies28.K28Z029.datum854.exponent Elkies28.K28Z029.datum855.exponent Elkies28.K28Z029.datum856.exponent
    Elkies28.K28Z029.datum854.root Elkies28.K28Z029.datum855.root Elkies28.K28Z029.datum856.root
    77271 77272 77273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum854 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum854 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum854 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum855 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum855 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum855 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum856 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum856 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum856 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146559) =
      [(77271, 2), (77272, 2), (77273, 2)])

/-- Fully split scalar CSR row 146560, above 983189. -/
theorem row_146560 : ordinaryPi (FullData.A.row (146560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983189) := ⟨Elkies28.K28Z029.datum857.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146560 : Fin 149155) 983189
    Elkies28.K28Z029.datum857.translatedRoot Elkies28.K28Z029.datum858.translatedRoot Elkies28.K28Z029.datum859.translatedRoot
    Elkies28.K28Z029.datum857.exponent Elkies28.K28Z029.datum858.exponent Elkies28.K28Z029.datum859.exponent
    Elkies28.K28Z029.datum857.root Elkies28.K28Z029.datum858.root Elkies28.K28Z029.datum859.root
    77274 77275 77276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum857 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum857 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum857 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum858 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum858 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum858 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum859 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum859 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum859 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146560) =
      [(77274, 2), (77275, 2), (77276, 2)])

/-- Fully split scalar CSR row 146561, above 983299. -/
theorem row_146561 : ordinaryPi (FullData.A.row (146561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983299) := ⟨Elkies28.K28Z029.datum863.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146561 : Fin 149155) 983299
    Elkies28.K28Z029.datum863.translatedRoot Elkies28.K28Z029.datum864.translatedRoot Elkies28.K28Z029.datum865.translatedRoot
    Elkies28.K28Z029.datum863.exponent Elkies28.K28Z029.datum864.exponent Elkies28.K28Z029.datum865.exponent
    Elkies28.K28Z029.datum863.root Elkies28.K28Z029.datum864.root Elkies28.K28Z029.datum865.root
    77280 77281 77282
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum863 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum863 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum863 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum864 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum864 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum864 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum865 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum865 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum865 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77282, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146561) =
      [(77280, 2), (77281, 2), (77282, 2)])

/-- Fully split scalar CSR row 146562, above 983317. -/
theorem row_146562 : ordinaryPi (FullData.A.row (146562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983317) := ⟨Elkies28.K28Z029.datum866.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146562 : Fin 149155) 983317
    Elkies28.K28Z029.datum866.translatedRoot Elkies28.K28Z029.datum867.translatedRoot Elkies28.K28Z029.datum868.translatedRoot
    Elkies28.K28Z029.datum866.exponent Elkies28.K28Z029.datum867.exponent Elkies28.K28Z029.datum868.exponent
    Elkies28.K28Z029.datum866.root Elkies28.K28Z029.datum867.root Elkies28.K28Z029.datum868.root
    77283 77284 77285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum866 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum866 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum866 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum867 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum867 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum867 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum868 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum868 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum868 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146562) =
      [(77283, 2), (77284, 2), (77285, 2)])

/-- Fully split scalar CSR row 146563, above 983363. -/
theorem row_146563 : ordinaryPi (FullData.A.row (146563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983363) := ⟨Elkies28.K28Z029.datum872.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146563 : Fin 149155) 983363
    Elkies28.K28Z029.datum872.translatedRoot Elkies28.K28Z029.datum873.translatedRoot Elkies28.K28Z029.datum874.translatedRoot
    Elkies28.K28Z029.datum872.exponent Elkies28.K28Z029.datum873.exponent Elkies28.K28Z029.datum874.exponent
    Elkies28.K28Z029.datum872.root Elkies28.K28Z029.datum873.root Elkies28.K28Z029.datum874.root
    77289 77290 77291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum872 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum872 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum872 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum873 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum873 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum873 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum874 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum874 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum874 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146563) =
      [(77289, 2), (77290, 2), (77291, 2)])

/-- Fully split scalar CSR row 146564, above 983377. -/
theorem row_146564 : ordinaryPi (FullData.A.row (146564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983377) := ⟨Elkies28.K28Z029.datum876.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146564 : Fin 149155) 983377
    Elkies28.K28Z029.datum876.translatedRoot Elkies28.K28Z029.datum877.translatedRoot Elkies28.K28Z029.datum878.translatedRoot
    Elkies28.K28Z029.datum876.exponent Elkies28.K28Z029.datum877.exponent Elkies28.K28Z029.datum878.exponent
    Elkies28.K28Z029.datum876.root Elkies28.K28Z029.datum877.root Elkies28.K28Z029.datum878.root
    77293 77294 77295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum876 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum876 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum876 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum877 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum877 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum877 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum878 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum878 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum878 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146564) =
      [(77293, 2), (77294, 2), (77295, 2)])

/-- Fully split scalar CSR row 146565, above 983441. -/
theorem row_146565 : ordinaryPi (FullData.A.row (146565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983441) := ⟨Elkies28.K28Z029.datum880.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146565 : Fin 149155) 983441
    Elkies28.K28Z029.datum880.translatedRoot Elkies28.K28Z029.datum881.translatedRoot Elkies28.K28Z029.datum882.translatedRoot
    Elkies28.K28Z029.datum880.exponent Elkies28.K28Z029.datum881.exponent Elkies28.K28Z029.datum882.exponent
    Elkies28.K28Z029.datum880.root Elkies28.K28Z029.datum881.root Elkies28.K28Z029.datum882.root
    77297 77298 77299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum880 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum880 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum880 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum881 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum881 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum881 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum882 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum882 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum882 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146565) =
      [(77297, 2), (77298, 2), (77299, 2)])

/-- Fully split scalar CSR row 146566, above 983461. -/
theorem row_146566 : ordinaryPi (FullData.A.row (146566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983461) := ⟨Elkies28.K28Z029.datum885.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146566 : Fin 149155) 983461
    Elkies28.K28Z029.datum885.translatedRoot Elkies28.K28Z029.datum886.translatedRoot Elkies28.K28Z029.datum887.translatedRoot
    Elkies28.K28Z029.datum885.exponent Elkies28.K28Z029.datum886.exponent Elkies28.K28Z029.datum887.exponent
    Elkies28.K28Z029.datum885.root Elkies28.K28Z029.datum886.root Elkies28.K28Z029.datum887.root
    77302 77303 77304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum885 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum885 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum885 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum886 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum886 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum886 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum887 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum887 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum887 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146566) =
      [(77302, 2), (77303, 2), (77304, 2)])

/-- Fully split scalar CSR row 146567, above 983491. -/
theorem row_146567 : ordinaryPi (FullData.A.row (146567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983491) := ⟨Elkies28.K28Z029.datum888.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146567 : Fin 149155) 983491
    Elkies28.K28Z029.datum888.translatedRoot Elkies28.K28Z029.datum889.translatedRoot Elkies28.K28Z029.datum890.translatedRoot
    Elkies28.K28Z029.datum888.exponent Elkies28.K28Z029.datum889.exponent Elkies28.K28Z029.datum890.exponent
    Elkies28.K28Z029.datum888.root Elkies28.K28Z029.datum889.root Elkies28.K28Z029.datum890.root
    77305 77306 77307
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum888 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum888 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum888 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum889 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum889 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum889 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum890 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum890 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum890 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77307, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146567) =
      [(77305, 2), (77306, 2), (77307, 2)])

/-- Fully split scalar CSR row 146568, above 983699. -/
theorem row_146568 : ordinaryPi (FullData.A.row (146568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983699) := ⟨Elkies28.K28Z029.datum897.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146568 : Fin 149155) 983699
    Elkies28.K28Z029.datum897.translatedRoot Elkies28.K28Z029.datum898.translatedRoot Elkies28.K28Z029.datum899.translatedRoot
    Elkies28.K28Z029.datum897.exponent Elkies28.K28Z029.datum898.exponent Elkies28.K28Z029.datum899.exponent
    Elkies28.K28Z029.datum897.root Elkies28.K28Z029.datum898.root Elkies28.K28Z029.datum899.root
    77314 77315 77316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum897 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum897 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum897 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum898 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum898 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum898 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum899 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum899 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum899 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146568) =
      [(77314, 2), (77315, 2), (77316, 2)])

/-- Fully split scalar CSR row 146569, above 983737. -/
theorem row_146569 : ordinaryPi (FullData.A.row (146569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983737) := ⟨Elkies28.K28Z029.datum901.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146569 : Fin 149155) 983737
    Elkies28.K28Z029.datum901.translatedRoot Elkies28.K28Z029.datum902.translatedRoot Elkies28.K28Z029.datum903.translatedRoot
    Elkies28.K28Z029.datum901.exponent Elkies28.K28Z029.datum902.exponent Elkies28.K28Z029.datum903.exponent
    Elkies28.K28Z029.datum901.root Elkies28.K28Z029.datum902.root Elkies28.K28Z029.datum903.root
    77318 77319 77320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum901 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum901 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum901 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum902 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum902 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum902 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum903 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum903 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum903 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146569) =
      [(77318, 2), (77319, 2), (77320, 2)])

/-- Fully split scalar CSR row 146570, above 983771. -/
theorem row_146570 : ordinaryPi (FullData.A.row (146570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983771) := ⟨Elkies28.K28Z029.datum904.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146570 : Fin 149155) 983771
    Elkies28.K28Z029.datum904.translatedRoot Elkies28.K28Z029.datum905.translatedRoot Elkies28.K28Z029.datum906.translatedRoot
    Elkies28.K28Z029.datum904.exponent Elkies28.K28Z029.datum905.exponent Elkies28.K28Z029.datum906.exponent
    Elkies28.K28Z029.datum904.root Elkies28.K28Z029.datum905.root Elkies28.K28Z029.datum906.root
    77321 77322 77323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum904 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum904 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum904 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum905 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum905 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum905 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum906 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum906 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum906 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146570) =
      [(77321, 2), (77322, 2), (77323, 2)])

/-- Fully split scalar CSR row 146571, above 983803. -/
theorem row_146571 : ordinaryPi (FullData.A.row (146571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983803) := ⟨Elkies28.K28Z029.datum908.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146571 : Fin 149155) 983803
    Elkies28.K28Z029.datum908.translatedRoot Elkies28.K28Z029.datum909.translatedRoot Elkies28.K28Z029.datum910.translatedRoot
    Elkies28.K28Z029.datum908.exponent Elkies28.K28Z029.datum909.exponent Elkies28.K28Z029.datum910.exponent
    Elkies28.K28Z029.datum908.root Elkies28.K28Z029.datum909.root Elkies28.K28Z029.datum910.root
    77325 77326 77327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum908 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum908 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum908 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum909 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum909 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum909 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum910 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum910 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum910 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146571) =
      [(77325, 2), (77326, 2), (77327, 2)])

/-- Fully split scalar CSR row 146572, above 983987. -/
theorem row_146572 : ordinaryPi (FullData.A.row (146572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 983987) := ⟨Elkies28.K28Z029.datum918.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146572 : Fin 149155) 983987
    Elkies28.K28Z029.datum918.translatedRoot Elkies28.K28Z029.datum919.translatedRoot Elkies28.K28Z029.datum920.translatedRoot
    Elkies28.K28Z029.datum918.exponent Elkies28.K28Z029.datum919.exponent Elkies28.K28Z029.datum920.exponent
    Elkies28.K28Z029.datum918.root Elkies28.K28Z029.datum919.root Elkies28.K28Z029.datum920.root
    77335 77336 77337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum918 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum918 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum918 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum919 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum919 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum919 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum920 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum920 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum920 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146572) =
      [(77335, 2), (77336, 2), (77337, 2)])

/-- Fully split scalar CSR row 146573, above 984037. -/
theorem row_146573 : ordinaryPi (FullData.A.row (146573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984037) := ⟨Elkies28.K28Z029.datum923.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146573 : Fin 149155) 984037
    Elkies28.K28Z029.datum923.translatedRoot Elkies28.K28Z029.datum924.translatedRoot Elkies28.K28Z029.datum925.translatedRoot
    Elkies28.K28Z029.datum923.exponent Elkies28.K28Z029.datum924.exponent Elkies28.K28Z029.datum925.exponent
    Elkies28.K28Z029.datum923.root Elkies28.K28Z029.datum924.root Elkies28.K28Z029.datum925.root
    77340 77341 77342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum923 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum923 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum923 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum924 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum924 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum924 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum925 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum925 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum925 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146573) =
      [(77340, 2), (77341, 2), (77342, 2)])

/-- Fully split scalar CSR row 146574, above 984149. -/
theorem row_146574 : ordinaryPi (FullData.A.row (146574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984149) := ⟨Elkies28.K28Z029.datum929.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146574 : Fin 149155) 984149
    Elkies28.K28Z029.datum929.translatedRoot Elkies28.K28Z029.datum930.translatedRoot Elkies28.K28Z029.datum931.translatedRoot
    Elkies28.K28Z029.datum929.exponent Elkies28.K28Z029.datum930.exponent Elkies28.K28Z029.datum931.exponent
    Elkies28.K28Z029.datum929.root Elkies28.K28Z029.datum930.root Elkies28.K28Z029.datum931.root
    77346 77347 77348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum929 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum929 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum929 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum930 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum930 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum930 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum931 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum931 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum931 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146574) =
      [(77346, 2), (77347, 2), (77348, 2)])

/-- Fully split scalar CSR row 146575, above 984199. -/
theorem row_146575 : ordinaryPi (FullData.A.row (146575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984199) := ⟨Elkies28.K28Z029.datum933.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146575 : Fin 149155) 984199
    Elkies28.K28Z029.datum933.translatedRoot Elkies28.K28Z029.datum934.translatedRoot Elkies28.K28Z029.datum935.translatedRoot
    Elkies28.K28Z029.datum933.exponent Elkies28.K28Z029.datum934.exponent Elkies28.K28Z029.datum935.exponent
    Elkies28.K28Z029.datum933.root Elkies28.K28Z029.datum934.root Elkies28.K28Z029.datum935.root
    77350 77351 77352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum933 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum933 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum933 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum934 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum934 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum934 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum935 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum935 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum935 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146575) =
      [(77350, 2), (77351, 2), (77352, 2)])

/-- Fully split scalar CSR row 146576, above 984323. -/
theorem row_146576 : ordinaryPi (FullData.A.row (146576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984323) := ⟨Elkies28.K28Z029.datum938.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146576 : Fin 149155) 984323
    Elkies28.K28Z029.datum938.translatedRoot Elkies28.K28Z029.datum939.translatedRoot Elkies28.K28Z029.datum940.translatedRoot
    Elkies28.K28Z029.datum938.exponent Elkies28.K28Z029.datum939.exponent Elkies28.K28Z029.datum940.exponent
    Elkies28.K28Z029.datum938.root Elkies28.K28Z029.datum939.root Elkies28.K28Z029.datum940.root
    77355 77356 77357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum938 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum938 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum938 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum939 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum939 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum939 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum940 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum940 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum940 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146576) =
      [(77355, 2), (77356, 2), (77357, 2)])

/-- Fully split scalar CSR row 146577, above 984341. -/
theorem row_146577 : ordinaryPi (FullData.A.row (146577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984341) := ⟨Elkies28.K28Z029.datum942.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146577 : Fin 149155) 984341
    Elkies28.K28Z029.datum942.translatedRoot Elkies28.K28Z029.datum943.translatedRoot Elkies28.K28Z029.datum944.translatedRoot
    Elkies28.K28Z029.datum942.exponent Elkies28.K28Z029.datum943.exponent Elkies28.K28Z029.datum944.exponent
    Elkies28.K28Z029.datum942.root Elkies28.K28Z029.datum943.root Elkies28.K28Z029.datum944.root
    77359 77360 77361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum942 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum942 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum942 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum943 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum943 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum943 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum944 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum944 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum944 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146577) =
      [(77359, 2), (77360, 2), (77361, 2)])

/-- Fully split scalar CSR row 146578, above 984349. -/
theorem row_146578 : ordinaryPi (FullData.A.row (146578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984349) := ⟨Elkies28.K28Z029.datum945.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146578 : Fin 149155) 984349
    Elkies28.K28Z029.datum945.translatedRoot Elkies28.K28Z029.datum946.translatedRoot Elkies28.K28Z029.datum947.translatedRoot
    Elkies28.K28Z029.datum945.exponent Elkies28.K28Z029.datum946.exponent Elkies28.K28Z029.datum947.exponent
    Elkies28.K28Z029.datum945.root Elkies28.K28Z029.datum946.root Elkies28.K28Z029.datum947.root
    77362 77363 77364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum945 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum945 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum945 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum946 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum946 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum946 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum947 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum947 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum947 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146578) =
      [(77362, 2), (77363, 2), (77364, 2)])

/-- Fully split scalar CSR row 146579, above 984437. -/
theorem row_146579 : ordinaryPi (FullData.A.row (146579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984437) := ⟨Elkies28.K28Z029.datum951.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146579 : Fin 149155) 984437
    Elkies28.K28Z029.datum951.translatedRoot Elkies28.K28Z029.datum952.translatedRoot Elkies28.K28Z029.datum953.translatedRoot
    Elkies28.K28Z029.datum951.exponent Elkies28.K28Z029.datum952.exponent Elkies28.K28Z029.datum953.exponent
    Elkies28.K28Z029.datum951.root Elkies28.K28Z029.datum952.root Elkies28.K28Z029.datum953.root
    77368 77369 77370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum951 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum951 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum951 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum952 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum952 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum952 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum953 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum953 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum953 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146579) =
      [(77368, 2), (77369, 2), (77370, 2)])

/-- Fully split scalar CSR row 146580, above 984457. -/
theorem row_146580 : ordinaryPi (FullData.A.row (146580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984457) := ⟨Elkies28.K28Z029.datum954.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146580 : Fin 149155) 984457
    Elkies28.K28Z029.datum954.translatedRoot Elkies28.K28Z029.datum955.translatedRoot Elkies28.K28Z029.datum956.translatedRoot
    Elkies28.K28Z029.datum954.exponent Elkies28.K28Z029.datum955.exponent Elkies28.K28Z029.datum956.exponent
    Elkies28.K28Z029.datum954.root Elkies28.K28Z029.datum955.root Elkies28.K28Z029.datum956.root
    77371 77372 77373
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum954 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum954 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum954 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum955 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum955 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum955 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum956 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum956 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum956 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77373, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146580) =
      [(77371, 2), (77372, 2), (77373, 2)])

/-- Fully split scalar CSR row 146581, above 984583. -/
theorem row_146581 : ordinaryPi (FullData.A.row (146581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984583) := ⟨Elkies28.K28Z029.datum961.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146581 : Fin 149155) 984583
    Elkies28.K28Z029.datum961.translatedRoot Elkies28.K28Z029.datum962.translatedRoot Elkies28.K28Z029.datum963.translatedRoot
    Elkies28.K28Z029.datum961.exponent Elkies28.K28Z029.datum962.exponent Elkies28.K28Z029.datum963.exponent
    Elkies28.K28Z029.datum961.root Elkies28.K28Z029.datum962.root Elkies28.K28Z029.datum963.root
    77378 77379 77380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum961 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum961 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum961 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum962 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum962 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum962 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum963 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum963 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum963 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146581) =
      [(77378, 2), (77379, 2), (77380, 2)])

/-- Fully split scalar CSR row 146582, above 984587. -/
theorem row_146582 : ordinaryPi (FullData.A.row (146582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984587) := ⟨Elkies28.K28Z029.datum964.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146582 : Fin 149155) 984587
    Elkies28.K28Z029.datum964.translatedRoot Elkies28.K28Z029.datum965.translatedRoot Elkies28.K28Z029.datum966.translatedRoot
    Elkies28.K28Z029.datum964.exponent Elkies28.K28Z029.datum965.exponent Elkies28.K28Z029.datum966.exponent
    Elkies28.K28Z029.datum964.root Elkies28.K28Z029.datum965.root Elkies28.K28Z029.datum966.root
    77381 77382 77383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum964 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum964 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum964 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum965 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum965 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum965 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum966 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum966 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum966 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146582) =
      [(77381, 2), (77382, 2), (77383, 2)])

/-- Fully split scalar CSR row 146583, above 984617. -/
theorem row_146583 : ordinaryPi (FullData.A.row (146583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984617) := ⟨Elkies28.K28Z029.datum968.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146583 : Fin 149155) 984617
    Elkies28.K28Z029.datum968.translatedRoot Elkies28.K28Z029.datum969.translatedRoot Elkies28.K28Z029.datum970.translatedRoot
    Elkies28.K28Z029.datum968.exponent Elkies28.K28Z029.datum969.exponent Elkies28.K28Z029.datum970.exponent
    Elkies28.K28Z029.datum968.root Elkies28.K28Z029.datum969.root Elkies28.K28Z029.datum970.root
    77385 77386 77387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum968 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum968 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum968 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum969 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum969 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum969 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum970 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum970 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum970 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146583) =
      [(77385, 2), (77386, 2), (77387, 2)])

/-- Fully split scalar CSR row 146584, above 984707. -/
theorem row_146584 : ordinaryPi (FullData.A.row (146584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984707) := ⟨Elkies28.K28Z029.datum972.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146584 : Fin 149155) 984707
    Elkies28.K28Z029.datum972.translatedRoot Elkies28.K28Z029.datum973.translatedRoot Elkies28.K28Z029.datum974.translatedRoot
    Elkies28.K28Z029.datum972.exponent Elkies28.K28Z029.datum973.exponent Elkies28.K28Z029.datum974.exponent
    Elkies28.K28Z029.datum972.root Elkies28.K28Z029.datum973.root Elkies28.K28Z029.datum974.root
    77389 77390 77391
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum972 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum972 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum972 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum973 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum973 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum973 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum974 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum974 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum974 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77391, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146584) =
      [(77389, 2), (77390, 2), (77391, 2)])

/-- Fully split scalar CSR row 146585, above 984733. -/
theorem row_146585 : ordinaryPi (FullData.A.row (146585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984733) := ⟨Elkies28.K28Z029.datum975.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146585 : Fin 149155) 984733
    Elkies28.K28Z029.datum975.translatedRoot Elkies28.K28Z029.datum976.translatedRoot Elkies28.K28Z029.datum977.translatedRoot
    Elkies28.K28Z029.datum975.exponent Elkies28.K28Z029.datum976.exponent Elkies28.K28Z029.datum977.exponent
    Elkies28.K28Z029.datum975.root Elkies28.K28Z029.datum976.root Elkies28.K28Z029.datum977.root
    77392 77393 77394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum975 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum975 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum975 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum976 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum976 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum976 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum977 ∈ Elkies28.K28C386.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum977 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum977 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146585) =
      [(77392, 2), (77393, 2), (77394, 2)])

/-- Fully split scalar CSR row 146586, above 984931. -/
theorem row_146586 : ordinaryPi (FullData.A.row (146586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 984931) := ⟨Elkies28.K28Z029.datum989.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146586 : Fin 149155) 984931
    Elkies28.K28Z029.datum989.translatedRoot Elkies28.K28Z029.datum990.translatedRoot Elkies28.K28Z029.datum991.translatedRoot
    Elkies28.K28Z029.datum989.exponent Elkies28.K28Z029.datum990.exponent Elkies28.K28Z029.datum991.exponent
    Elkies28.K28Z029.datum989.root Elkies28.K28Z029.datum990.root Elkies28.K28Z029.datum991.root
    77406 77407 77408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum989 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum989 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum989 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum990 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum990 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum990 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum991 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum991 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum991 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146586) =
      [(77406, 2), (77407, 2), (77408, 2)])

/-- Fully split scalar CSR row 146587, above 985129. -/
theorem row_146587 : ordinaryPi (FullData.A.row (146587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 985129) := ⟨Elkies28.K28Z030.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146587 : Fin 149155) 985129
    Elkies28.K28Z030.datum000.translatedRoot Elkies28.K28Z030.datum001.translatedRoot Elkies28.K28Z030.datum002.translatedRoot
    Elkies28.K28Z030.datum000.exponent Elkies28.K28Z030.datum001.exponent Elkies28.K28Z030.datum002.exponent
    Elkies28.K28Z030.datum000.root Elkies28.K28Z030.datum001.root Elkies28.K28Z030.datum002.root
    77417 77418 77419
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum000 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum000 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum000 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum001 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum001 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum001 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum002 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum002 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum002 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77419, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146587) =
      [(77417, 2), (77418, 2), (77419, 2)])

/-- Fully split scalar CSR row 146588, above 985213. -/
theorem row_146588 : ordinaryPi (FullData.A.row (146588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 985213) := ⟨Elkies28.K28Z030.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146588 : Fin 149155) 985213
    Elkies28.K28Z030.datum004.translatedRoot Elkies28.K28Z030.datum005.translatedRoot Elkies28.K28Z030.datum006.translatedRoot
    Elkies28.K28Z030.datum004.exponent Elkies28.K28Z030.datum005.exponent Elkies28.K28Z030.datum006.exponent
    Elkies28.K28Z030.datum004.root Elkies28.K28Z030.datum005.root Elkies28.K28Z030.datum006.root
    77421 77422 77423
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum004 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum004 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum004 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum005 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum005 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum005 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum006 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum006 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum006 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77423, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146588) =
      [(77421, 2), (77422, 2), (77423, 2)])

/-- Fully split scalar CSR row 146589, above 985291. -/
theorem row_146589 : ordinaryPi (FullData.A.row (146589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 985291) := ⟨Elkies28.K28Z030.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146589 : Fin 149155) 985291
    Elkies28.K28Z030.datum010.translatedRoot Elkies28.K28Z030.datum011.translatedRoot Elkies28.K28Z030.datum012.translatedRoot
    Elkies28.K28Z030.datum010.exponent Elkies28.K28Z030.datum011.exponent Elkies28.K28Z030.datum012.exponent
    Elkies28.K28Z030.datum010.root Elkies28.K28Z030.datum011.root Elkies28.K28Z030.datum012.root
    77427 77428 77429
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum010 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum010 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum010 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum011 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum011 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum011 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum012 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum012 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum012 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77429, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146589) =
      [(77427, 2), (77428, 2), (77429, 2)])

/-- Fully split scalar CSR row 146590, above 985339. -/
theorem row_146590 : ordinaryPi (FullData.A.row (146590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 985339) := ⟨Elkies28.K28Z030.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146590 : Fin 149155) 985339
    Elkies28.K28Z030.datum016.translatedRoot Elkies28.K28Z030.datum017.translatedRoot Elkies28.K28Z030.datum018.translatedRoot
    Elkies28.K28Z030.datum016.exponent Elkies28.K28Z030.datum017.exponent Elkies28.K28Z030.datum018.exponent
    Elkies28.K28Z030.datum016.root Elkies28.K28Z030.datum017.root Elkies28.K28Z030.datum018.root
    77433 77434 77435
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum016 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum016 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum016 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum017 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum017 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum017 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum018 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum018 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum018 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77435, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146590) =
      [(77433, 2), (77434, 2), (77435, 2)])

/-- Fully split scalar CSR row 146591, above 985399. -/
theorem row_146591 : ordinaryPi (FullData.A.row (146591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 985399) := ⟨Elkies28.K28Z030.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146591 : Fin 149155) 985399
    Elkies28.K28Z030.datum021.translatedRoot Elkies28.K28Z030.datum022.translatedRoot Elkies28.K28Z030.datum023.translatedRoot
    Elkies28.K28Z030.datum021.exponent Elkies28.K28Z030.datum022.exponent Elkies28.K28Z030.datum023.exponent
    Elkies28.K28Z030.datum021.root Elkies28.K28Z030.datum022.root Elkies28.K28Z030.datum023.root
    77438 77439 77440
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum021 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum021 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum021 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum022 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum022 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum022 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum023 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum023 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum023 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77440, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146591) =
      [(77438, 2), (77439, 2), (77440, 2)])

/-- Fully split scalar CSR row 146592, above 985499. -/
theorem row_146592 : ordinaryPi (FullData.A.row (146592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 985499) := ⟨Elkies28.K28Z030.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146592 : Fin 149155) 985499
    Elkies28.K28Z030.datum030.translatedRoot Elkies28.K28Z030.datum031.translatedRoot Elkies28.K28Z030.datum032.translatedRoot
    Elkies28.K28Z030.datum030.exponent Elkies28.K28Z030.datum031.exponent Elkies28.K28Z030.datum032.exponent
    Elkies28.K28Z030.datum030.root Elkies28.K28Z030.datum031.root Elkies28.K28Z030.datum032.root
    77447 77448 77449
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum030 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum030 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum030 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum031 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum031 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum031 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum032 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum032 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum032 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77449, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146592) =
      [(77447, 2), (77448, 2), (77449, 2)])

/-- Fully split scalar CSR row 146593, above 985703. -/
theorem row_146593 : ordinaryPi (FullData.A.row (146593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 985703) := ⟨Elkies28.K28Z030.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146593 : Fin 149155) 985703
    Elkies28.K28Z030.datum038.translatedRoot Elkies28.K28Z030.datum039.translatedRoot Elkies28.K28Z030.datum040.translatedRoot
    Elkies28.K28Z030.datum038.exponent Elkies28.K28Z030.datum039.exponent Elkies28.K28Z030.datum040.exponent
    Elkies28.K28Z030.datum038.root Elkies28.K28Z030.datum039.root Elkies28.K28Z030.datum040.root
    77455 77456 77457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum038 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum038 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum038 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum039 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum039 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum039 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum040 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum040 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum040 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146593) =
      [(77455, 2), (77456, 2), (77457, 2)])

/-- Fully split scalar CSR row 146594, above 985799. -/
theorem row_146594 : ordinaryPi (FullData.A.row (146594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 985799) := ⟨Elkies28.K28Z030.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146594 : Fin 149155) 985799
    Elkies28.K28Z030.datum046.translatedRoot Elkies28.K28Z030.datum047.translatedRoot Elkies28.K28Z030.datum048.translatedRoot
    Elkies28.K28Z030.datum046.exponent Elkies28.K28Z030.datum047.exponent Elkies28.K28Z030.datum048.exponent
    Elkies28.K28Z030.datum046.root Elkies28.K28Z030.datum047.root Elkies28.K28Z030.datum048.root
    77463 77464 77465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum046 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum046 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum046 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum047 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum047 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum047 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum048 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum048 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum048 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146594) =
      [(77463, 2), (77464, 2), (77465, 2)])

/-- Fully split scalar CSR row 146595, above 985921. -/
theorem row_146595 : ordinaryPi (FullData.A.row (146595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 985921) := ⟨Elkies28.K28Z030.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146595 : Fin 149155) 985921
    Elkies28.K28Z030.datum053.translatedRoot Elkies28.K28Z030.datum054.translatedRoot Elkies28.K28Z030.datum055.translatedRoot
    Elkies28.K28Z030.datum053.exponent Elkies28.K28Z030.datum054.exponent Elkies28.K28Z030.datum055.exponent
    Elkies28.K28Z030.datum053.root Elkies28.K28Z030.datum054.root Elkies28.K28Z030.datum055.root
    77470 77471 77472
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum053 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum053 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum053 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum054 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum054 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum054 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum055 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum055 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum055 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77472, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146595) =
      [(77470, 2), (77471, 2), (77472, 2)])

/-- Fully split scalar CSR row 146596, above 985979. -/
theorem row_146596 : ordinaryPi (FullData.A.row (146596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 985979) := ⟨Elkies28.K28Z030.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146596 : Fin 149155) 985979
    Elkies28.K28Z030.datum060.translatedRoot Elkies28.K28Z030.datum061.translatedRoot Elkies28.K28Z030.datum062.translatedRoot
    Elkies28.K28Z030.datum060.exponent Elkies28.K28Z030.datum061.exponent Elkies28.K28Z030.datum062.exponent
    Elkies28.K28Z030.datum060.root Elkies28.K28Z030.datum061.root Elkies28.K28Z030.datum062.root
    77477 77478 77479
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum060 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum060 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum060 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum061 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum061 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum061 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum062 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum062 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum062 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77479, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146596) =
      [(77477, 2), (77478, 2), (77479, 2)])

/-- Fully split scalar CSR row 146597, above 986047. -/
theorem row_146597 : ordinaryPi (FullData.A.row (146597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 986047) := ⟨Elkies28.K28Z030.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146597 : Fin 149155) 986047
    Elkies28.K28Z030.datum067.translatedRoot Elkies28.K28Z030.datum068.translatedRoot Elkies28.K28Z030.datum069.translatedRoot
    Elkies28.K28Z030.datum067.exponent Elkies28.K28Z030.datum068.exponent Elkies28.K28Z030.datum069.exponent
    Elkies28.K28Z030.datum067.root Elkies28.K28Z030.datum068.root Elkies28.K28Z030.datum069.root
    77484 77485 77486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum067 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum067 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum067 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum068 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum068 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum068 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum069 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum069 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum069 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146597) =
      [(77484, 2), (77485, 2), (77486, 2)])

/-- Fully split scalar CSR row 146598, above 986147. -/
theorem row_146598 : ordinaryPi (FullData.A.row (146598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 986147) := ⟨Elkies28.K28Z030.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146598 : Fin 149155) 986147
    Elkies28.K28Z030.datum070.translatedRoot Elkies28.K28Z030.datum071.translatedRoot Elkies28.K28Z030.datum072.translatedRoot
    Elkies28.K28Z030.datum070.exponent Elkies28.K28Z030.datum071.exponent Elkies28.K28Z030.datum072.exponent
    Elkies28.K28Z030.datum070.root Elkies28.K28Z030.datum071.root Elkies28.K28Z030.datum072.root
    77487 77488 77489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum070 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum070 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum070 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum071 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum071 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum071 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum072 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum072 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum072 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146598) =
      [(77487, 2), (77488, 2), (77489, 2)])

/-- Fully split scalar CSR row 146599, above 986189. -/
theorem row_146599 : ordinaryPi (FullData.A.row (146599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 986189) := ⟨Elkies28.K28Z030.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146599 : Fin 149155) 986189
    Elkies28.K28Z030.datum075.translatedRoot Elkies28.K28Z030.datum076.translatedRoot Elkies28.K28Z030.datum077.translatedRoot
    Elkies28.K28Z030.datum075.exponent Elkies28.K28Z030.datum076.exponent Elkies28.K28Z030.datum077.exponent
    Elkies28.K28Z030.datum075.root Elkies28.K28Z030.datum076.root Elkies28.K28Z030.datum077.root
    77492 77493 77494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum075 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum075 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum075 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum076 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum076 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum076 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum077 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum077 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum077 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146599) =
      [(77492, 2), (77493, 2), (77494, 2)])

/-- Fully split scalar CSR row 146600, above 986287. -/
theorem row_146600 : ordinaryPi (FullData.A.row (146600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 986287) := ⟨Elkies28.K28Z030.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146600 : Fin 149155) 986287
    Elkies28.K28Z030.datum084.translatedRoot Elkies28.K28Z030.datum085.translatedRoot Elkies28.K28Z030.datum086.translatedRoot
    Elkies28.K28Z030.datum084.exponent Elkies28.K28Z030.datum085.exponent Elkies28.K28Z030.datum086.exponent
    Elkies28.K28Z030.datum084.root Elkies28.K28Z030.datum085.root Elkies28.K28Z030.datum086.root
    77501 77502 77503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum084 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum084 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum084 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum085 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum085 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum085 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum086 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum086 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum086 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146600) =
      [(77501, 2), (77502, 2), (77503, 2)])

/-- Fully split scalar CSR row 146601, above 986369. -/
theorem row_146601 : ordinaryPi (FullData.A.row (146601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 986369) := ⟨Elkies28.K28Z030.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146601 : Fin 149155) 986369
    Elkies28.K28Z030.datum088.translatedRoot Elkies28.K28Z030.datum089.translatedRoot Elkies28.K28Z030.datum090.translatedRoot
    Elkies28.K28Z030.datum088.exponent Elkies28.K28Z030.datum089.exponent Elkies28.K28Z030.datum090.exponent
    Elkies28.K28Z030.datum088.root Elkies28.K28Z030.datum089.root Elkies28.K28Z030.datum090.root
    77505 77506 77507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum088 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum088 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum088 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum089 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum089 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum089 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum090 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum090 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum090 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146601) =
      [(77505, 2), (77506, 2), (77507, 2)])

/-- Fully split scalar CSR row 146602, above 986471. -/
theorem row_146602 : ordinaryPi (FullData.A.row (146602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 986471) := ⟨Elkies28.K28Z030.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146602 : Fin 149155) 986471
    Elkies28.K28Z030.datum095.translatedRoot Elkies28.K28Z030.datum096.translatedRoot Elkies28.K28Z030.datum097.translatedRoot
    Elkies28.K28Z030.datum095.exponent Elkies28.K28Z030.datum096.exponent Elkies28.K28Z030.datum097.exponent
    Elkies28.K28Z030.datum095.root Elkies28.K28Z030.datum096.root Elkies28.K28Z030.datum097.root
    77512 77513 77514
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum095 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum095 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum095 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum096 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum096 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum096 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum097 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum097 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum097 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77514, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146602) =
      [(77512, 2), (77513, 2), (77514, 2)])

/-- Fully split scalar CSR row 146603, above 986599. -/
theorem row_146603 : ordinaryPi (FullData.A.row (146603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 986599) := ⟨Elkies28.K28Z030.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146603 : Fin 149155) 986599
    Elkies28.K28Z030.datum105.translatedRoot Elkies28.K28Z030.datum106.translatedRoot Elkies28.K28Z030.datum107.translatedRoot
    Elkies28.K28Z030.datum105.exponent Elkies28.K28Z030.datum106.exponent Elkies28.K28Z030.datum107.exponent
    Elkies28.K28Z030.datum105.root Elkies28.K28Z030.datum106.root Elkies28.K28Z030.datum107.root
    77522 77523 77524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum105 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum105 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum105 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum106 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum106 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum106 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum107 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum107 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum107 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146603) =
      [(77522, 2), (77523, 2), (77524, 2)])

/-- Fully split scalar CSR row 146604, above 986633. -/
theorem row_146604 : ordinaryPi (FullData.A.row (146604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 986633) := ⟨Elkies28.K28Z030.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146604 : Fin 149155) 986633
    Elkies28.K28Z030.datum108.translatedRoot Elkies28.K28Z030.datum109.translatedRoot Elkies28.K28Z030.datum110.translatedRoot
    Elkies28.K28Z030.datum108.exponent Elkies28.K28Z030.datum109.exponent Elkies28.K28Z030.datum110.exponent
    Elkies28.K28Z030.datum108.root Elkies28.K28Z030.datum109.root Elkies28.K28Z030.datum110.root
    77525 77526 77527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum108 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum108 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum108 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum109 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum109 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum109 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum110 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum110 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum110 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146604) =
      [(77525, 2), (77526, 2), (77527, 2)])

/-- Fully split scalar CSR row 146605, above 986693. -/
theorem row_146605 : ordinaryPi (FullData.A.row (146605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 986693) := ⟨Elkies28.K28Z030.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146605 : Fin 149155) 986693
    Elkies28.K28Z030.datum113.translatedRoot Elkies28.K28Z030.datum114.translatedRoot Elkies28.K28Z030.datum115.translatedRoot
    Elkies28.K28Z030.datum113.exponent Elkies28.K28Z030.datum114.exponent Elkies28.K28Z030.datum115.exponent
    Elkies28.K28Z030.datum113.root Elkies28.K28Z030.datum114.root Elkies28.K28Z030.datum115.root
    77530 77531 77532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum113 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum113 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum113 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum114 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum114 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum114 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum115 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum115 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum115 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146605) =
      [(77530, 2), (77531, 2), (77532, 2)])

/-- Fully split scalar CSR row 146606, above 986759. -/
theorem row_146606 : ordinaryPi (FullData.A.row (146606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 986759) := ⟨Elkies28.K28Z030.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146606 : Fin 149155) 986759
    Elkies28.K28Z030.datum118.translatedRoot Elkies28.K28Z030.datum119.translatedRoot Elkies28.K28Z030.datum120.translatedRoot
    Elkies28.K28Z030.datum118.exponent Elkies28.K28Z030.datum119.exponent Elkies28.K28Z030.datum120.exponent
    Elkies28.K28Z030.datum118.root Elkies28.K28Z030.datum119.root Elkies28.K28Z030.datum120.root
    77535 77536 77537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum118 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum118 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum118 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum119 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum119 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum119 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum120 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum120 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum120 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146606) =
      [(77535, 2), (77536, 2), (77537, 2)])

/-- Fully split scalar CSR row 146607, above 986927. -/
theorem row_146607 : ordinaryPi (FullData.A.row (146607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 986927) := ⟨Elkies28.K28Z030.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146607 : Fin 149155) 986927
    Elkies28.K28Z030.datum128.translatedRoot Elkies28.K28Z030.datum129.translatedRoot Elkies28.K28Z030.datum130.translatedRoot
    Elkies28.K28Z030.datum128.exponent Elkies28.K28Z030.datum129.exponent Elkies28.K28Z030.datum130.exponent
    Elkies28.K28Z030.datum128.root Elkies28.K28Z030.datum129.root Elkies28.K28Z030.datum130.root
    77545 77546 77547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum128 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum128 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum128 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum129 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum129 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum129 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum130 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum130 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum130 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146607) =
      [(77545, 2), (77546, 2), (77547, 2)])

/-- Fully split scalar CSR row 146608, above 986983. -/
theorem row_146608 : ordinaryPi (FullData.A.row (146608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 986983) := ⟨Elkies28.K28Z030.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146608 : Fin 149155) 986983
    Elkies28.K28Z030.datum134.translatedRoot Elkies28.K28Z030.datum135.translatedRoot Elkies28.K28Z030.datum136.translatedRoot
    Elkies28.K28Z030.datum134.exponent Elkies28.K28Z030.datum135.exponent Elkies28.K28Z030.datum136.exponent
    Elkies28.K28Z030.datum134.root Elkies28.K28Z030.datum135.root Elkies28.K28Z030.datum136.root
    77551 77552 77553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum134 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum134 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum134 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum135 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum135 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum135 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum136 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum136 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum136 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146608) =
      [(77551, 2), (77552, 2), (77553, 2)])

/-- Fully split scalar CSR row 146609, above 986989. -/
theorem row_146609 : ordinaryPi (FullData.A.row (146609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 986989) := ⟨Elkies28.K28Z030.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146609 : Fin 149155) 986989
    Elkies28.K28Z030.datum137.translatedRoot Elkies28.K28Z030.datum138.translatedRoot Elkies28.K28Z030.datum139.translatedRoot
    Elkies28.K28Z030.datum137.exponent Elkies28.K28Z030.datum138.exponent Elkies28.K28Z030.datum139.exponent
    Elkies28.K28Z030.datum137.root Elkies28.K28Z030.datum138.root Elkies28.K28Z030.datum139.root
    77554 77555 77556
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum137 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum137 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum137 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum138 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum138 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum138 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum139 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum139 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum139 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77556, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146609) =
      [(77554, 2), (77555, 2), (77556, 2)])

/-- Fully split scalar CSR row 146610, above 987101. -/
theorem row_146610 : ordinaryPi (FullData.A.row (146610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 987101) := ⟨Elkies28.K28Z030.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146610 : Fin 149155) 987101
    Elkies28.K28Z030.datum148.translatedRoot Elkies28.K28Z030.datum149.translatedRoot Elkies28.K28Z030.datum150.translatedRoot
    Elkies28.K28Z030.datum148.exponent Elkies28.K28Z030.datum149.exponent Elkies28.K28Z030.datum150.exponent
    Elkies28.K28Z030.datum148.root Elkies28.K28Z030.datum149.root Elkies28.K28Z030.datum150.root
    77565 77566 77567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum148 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum148 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum148 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum149 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum149 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum149 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum150 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum150 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum150 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146610) =
      [(77565, 2), (77566, 2), (77567, 2)])

/-- Fully split scalar CSR row 146611, above 987127. -/
theorem row_146611 : ordinaryPi (FullData.A.row (146611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 987127) := ⟨Elkies28.K28Z030.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146611 : Fin 149155) 987127
    Elkies28.K28Z030.datum151.translatedRoot Elkies28.K28Z030.datum152.translatedRoot Elkies28.K28Z030.datum153.translatedRoot
    Elkies28.K28Z030.datum151.exponent Elkies28.K28Z030.datum152.exponent Elkies28.K28Z030.datum153.exponent
    Elkies28.K28Z030.datum151.root Elkies28.K28Z030.datum152.root Elkies28.K28Z030.datum153.root
    77568 77569 77570
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum151 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum151 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum151 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum152 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum152 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum152 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum153 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum153 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum153 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77570, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146611) =
      [(77568, 2), (77569, 2), (77570, 2)])

/-- Fully split scalar CSR row 146612, above 987191. -/
theorem row_146612 : ordinaryPi (FullData.A.row (146612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 987191) := ⟨Elkies28.K28Z030.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146612 : Fin 149155) 987191
    Elkies28.K28Z030.datum154.translatedRoot Elkies28.K28Z030.datum155.translatedRoot Elkies28.K28Z030.datum156.translatedRoot
    Elkies28.K28Z030.datum154.exponent Elkies28.K28Z030.datum155.exponent Elkies28.K28Z030.datum156.exponent
    Elkies28.K28Z030.datum154.root Elkies28.K28Z030.datum155.root Elkies28.K28Z030.datum156.root
    77571 77572 77573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum154 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum154 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum154 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum155 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum155 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum155 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum156 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum156 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum156 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146612) =
      [(77571, 2), (77572, 2), (77573, 2)])

/-- Fully split scalar CSR row 146613, above 987353. -/
theorem row_146613 : ordinaryPi (FullData.A.row (146613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 987353) := ⟨Elkies28.K28Z030.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146613 : Fin 149155) 987353
    Elkies28.K28Z030.datum162.translatedRoot Elkies28.K28Z030.datum163.translatedRoot Elkies28.K28Z030.datum164.translatedRoot
    Elkies28.K28Z030.datum162.exponent Elkies28.K28Z030.datum163.exponent Elkies28.K28Z030.datum164.exponent
    Elkies28.K28Z030.datum162.root Elkies28.K28Z030.datum163.root Elkies28.K28Z030.datum164.root
    77579 77580 77581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum162 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum162 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum162 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum163 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum163 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum163 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum164 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum164 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum164 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146613) =
      [(77579, 2), (77580, 2), (77581, 2)])

/-- Fully split scalar CSR row 146614, above 987361. -/
theorem row_146614 : ordinaryPi (FullData.A.row (146614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 987361) := ⟨Elkies28.K28Z030.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146614 : Fin 149155) 987361
    Elkies28.K28Z030.datum165.translatedRoot Elkies28.K28Z030.datum166.translatedRoot Elkies28.K28Z030.datum167.translatedRoot
    Elkies28.K28Z030.datum165.exponent Elkies28.K28Z030.datum166.exponent Elkies28.K28Z030.datum167.exponent
    Elkies28.K28Z030.datum165.root Elkies28.K28Z030.datum166.root Elkies28.K28Z030.datum167.root
    77582 77583 77584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum165 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum165 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum165 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum166 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum166 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum166 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum167 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum167 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum167 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146614) =
      [(77582, 2), (77583, 2), (77584, 2)])

/-- Fully split scalar CSR row 146615, above 987383. -/
theorem row_146615 : ordinaryPi (FullData.A.row (146615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 987383) := ⟨Elkies28.K28Z030.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146615 : Fin 149155) 987383
    Elkies28.K28Z030.datum168.translatedRoot Elkies28.K28Z030.datum169.translatedRoot Elkies28.K28Z030.datum170.translatedRoot
    Elkies28.K28Z030.datum168.exponent Elkies28.K28Z030.datum169.exponent Elkies28.K28Z030.datum170.exponent
    Elkies28.K28Z030.datum168.root Elkies28.K28Z030.datum169.root Elkies28.K28Z030.datum170.root
    77585 77586 77587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum168 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum168 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum168 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum169 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum169 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum169 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum170 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum170 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum170 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146615) =
      [(77585, 2), (77586, 2), (77587, 2)])

/-- Fully split scalar CSR row 146616, above 987509. -/
theorem row_146616 : ordinaryPi (FullData.A.row (146616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 987509) := ⟨Elkies28.K28Z030.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146616 : Fin 149155) 987509
    Elkies28.K28Z030.datum175.translatedRoot Elkies28.K28Z030.datum176.translatedRoot Elkies28.K28Z030.datum177.translatedRoot
    Elkies28.K28Z030.datum175.exponent Elkies28.K28Z030.datum176.exponent Elkies28.K28Z030.datum177.exponent
    Elkies28.K28Z030.datum175.root Elkies28.K28Z030.datum176.root Elkies28.K28Z030.datum177.root
    77592 77593 77594
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum175 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum175 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum175 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum176 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum176 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum176 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum177 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum177 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum177 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77594, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146616) =
      [(77592, 2), (77593, 2), (77594, 2)])

/-- Fully split scalar CSR row 146617, above 987607. -/
theorem row_146617 : ordinaryPi (FullData.A.row (146617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 987607) := ⟨Elkies28.K28Z030.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146617 : Fin 149155) 987607
    Elkies28.K28Z030.datum182.translatedRoot Elkies28.K28Z030.datum183.translatedRoot Elkies28.K28Z030.datum184.translatedRoot
    Elkies28.K28Z030.datum182.exponent Elkies28.K28Z030.datum183.exponent Elkies28.K28Z030.datum184.exponent
    Elkies28.K28Z030.datum182.root Elkies28.K28Z030.datum183.root Elkies28.K28Z030.datum184.root
    77599 77600 77601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum182 ∈ Elkies28.K28C387.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum182 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum182 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum183 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum183 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum183 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum184 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum184 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum184 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146617) =
      [(77599, 2), (77600, 2), (77601, 2)])

/-- Fully split scalar CSR row 146618, above 987659. -/
theorem row_146618 : ordinaryPi (FullData.A.row (146618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 987659) := ⟨Elkies28.K28Z030.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146618 : Fin 149155) 987659
    Elkies28.K28Z030.datum186.translatedRoot Elkies28.K28Z030.datum187.translatedRoot Elkies28.K28Z030.datum188.translatedRoot
    Elkies28.K28Z030.datum186.exponent Elkies28.K28Z030.datum187.exponent Elkies28.K28Z030.datum188.exponent
    Elkies28.K28Z030.datum186.root Elkies28.K28Z030.datum187.root Elkies28.K28Z030.datum188.root
    77603 77604 77605
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum186 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum186 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum186 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum187 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum187 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum187 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum188 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum188 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum188 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77605, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146618) =
      [(77603, 2), (77604, 2), (77605, 2)])

/-- Fully split scalar CSR row 146619, above 987821. -/
theorem row_146619 : ordinaryPi (FullData.A.row (146619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 987821) := ⟨Elkies28.K28Z030.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146619 : Fin 149155) 987821
    Elkies28.K28Z030.datum194.translatedRoot Elkies28.K28Z030.datum195.translatedRoot Elkies28.K28Z030.datum196.translatedRoot
    Elkies28.K28Z030.datum194.exponent Elkies28.K28Z030.datum195.exponent Elkies28.K28Z030.datum196.exponent
    Elkies28.K28Z030.datum194.root Elkies28.K28Z030.datum195.root Elkies28.K28Z030.datum196.root
    77611 77612 77613
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum194 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum194 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum194 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum195 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum195 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum195 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum196 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum196 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum196 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77613, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146619) =
      [(77611, 2), (77612, 2), (77613, 2)])

/-- Fully split scalar CSR row 146620, above 987869. -/
theorem row_146620 : ordinaryPi (FullData.A.row (146620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 987869) := ⟨Elkies28.K28Z030.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146620 : Fin 149155) 987869
    Elkies28.K28Z030.datum197.translatedRoot Elkies28.K28Z030.datum198.translatedRoot Elkies28.K28Z030.datum199.translatedRoot
    Elkies28.K28Z030.datum197.exponent Elkies28.K28Z030.datum198.exponent Elkies28.K28Z030.datum199.exponent
    Elkies28.K28Z030.datum197.root Elkies28.K28Z030.datum198.root Elkies28.K28Z030.datum199.root
    77614 77615 77616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum197 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum197 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum197 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum198 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum198 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum198 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum199 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum199 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum199 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146620) =
      [(77614, 2), (77615, 2), (77616, 2)])

/-- Fully split scalar CSR row 146621, above 987929. -/
theorem row_146621 : ordinaryPi (FullData.A.row (146621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 987929) := ⟨Elkies28.K28Z030.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146621 : Fin 149155) 987929
    Elkies28.K28Z030.datum200.translatedRoot Elkies28.K28Z030.datum201.translatedRoot Elkies28.K28Z030.datum202.translatedRoot
    Elkies28.K28Z030.datum200.exponent Elkies28.K28Z030.datum201.exponent Elkies28.K28Z030.datum202.exponent
    Elkies28.K28Z030.datum200.root Elkies28.K28Z030.datum201.root Elkies28.K28Z030.datum202.root
    77617 77618 77619
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum200 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum200 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum200 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum201 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum201 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum201 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum202 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum202 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum202 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77619, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146621) =
      [(77617, 2), (77618, 2), (77619, 2)])

/-- Fully split scalar CSR row 146622, above 987971. -/
theorem row_146622 : ordinaryPi (FullData.A.row (146622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 987971) := ⟨Elkies28.K28Z030.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146622 : Fin 149155) 987971
    Elkies28.K28Z030.datum204.translatedRoot Elkies28.K28Z030.datum205.translatedRoot Elkies28.K28Z030.datum206.translatedRoot
    Elkies28.K28Z030.datum204.exponent Elkies28.K28Z030.datum205.exponent Elkies28.K28Z030.datum206.exponent
    Elkies28.K28Z030.datum204.root Elkies28.K28Z030.datum205.root Elkies28.K28Z030.datum206.root
    77621 77622 77623
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum204 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum204 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum204 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum205 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum205 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum205 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum206 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum206 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum206 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77623, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146622) =
      [(77621, 2), (77622, 2), (77623, 2)])

/-- Fully split scalar CSR row 146623, above 988093. -/
theorem row_146623 : ordinaryPi (FullData.A.row (146623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 988093) := ⟨Elkies28.K28Z030.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146623 : Fin 149155) 988093
    Elkies28.K28Z030.datum215.translatedRoot Elkies28.K28Z030.datum216.translatedRoot Elkies28.K28Z030.datum217.translatedRoot
    Elkies28.K28Z030.datum215.exponent Elkies28.K28Z030.datum216.exponent Elkies28.K28Z030.datum217.exponent
    Elkies28.K28Z030.datum215.root Elkies28.K28Z030.datum216.root Elkies28.K28Z030.datum217.root
    77632 77633 77634
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum215 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum215 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum215 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum216 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum216 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum216 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum217 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum217 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum217 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77634, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146623) =
      [(77632, 2), (77633, 2), (77634, 2)])

/-- Fully split scalar CSR row 146624, above 988511. -/
theorem row_146624 : ordinaryPi (FullData.A.row (146624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 988511) := ⟨Elkies28.K28Z030.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146624 : Fin 149155) 988511
    Elkies28.K28Z030.datum232.translatedRoot Elkies28.K28Z030.datum233.translatedRoot Elkies28.K28Z030.datum234.translatedRoot
    Elkies28.K28Z030.datum232.exponent Elkies28.K28Z030.datum233.exponent Elkies28.K28Z030.datum234.exponent
    Elkies28.K28Z030.datum232.root Elkies28.K28Z030.datum233.root Elkies28.K28Z030.datum234.root
    77649 77650 77651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum232 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum232 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum232 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum233 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum233 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum233 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum234 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum234 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum234 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146624) =
      [(77649, 2), (77650, 2), (77651, 2)])

/-- Fully split scalar CSR row 146625, above 988579. -/
theorem row_146625 : ordinaryPi (FullData.A.row (146625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 988579) := ⟨Elkies28.K28Z030.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146625 : Fin 149155) 988579
    Elkies28.K28Z030.datum236.translatedRoot Elkies28.K28Z030.datum237.translatedRoot Elkies28.K28Z030.datum238.translatedRoot
    Elkies28.K28Z030.datum236.exponent Elkies28.K28Z030.datum237.exponent Elkies28.K28Z030.datum238.exponent
    Elkies28.K28Z030.datum236.root Elkies28.K28Z030.datum237.root Elkies28.K28Z030.datum238.root
    77653 77654 77655
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum236 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum236 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum236 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum237 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum237 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum237 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum238 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum238 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum238 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77655, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146625) =
      [(77653, 2), (77654, 2), (77655, 2)])

/-- Fully split scalar CSR row 146626, above 988661. -/
theorem row_146626 : ordinaryPi (FullData.A.row (146626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 988661) := ⟨Elkies28.K28Z030.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146626 : Fin 149155) 988661
    Elkies28.K28Z030.datum242.translatedRoot Elkies28.K28Z030.datum243.translatedRoot Elkies28.K28Z030.datum244.translatedRoot
    Elkies28.K28Z030.datum242.exponent Elkies28.K28Z030.datum243.exponent Elkies28.K28Z030.datum244.exponent
    Elkies28.K28Z030.datum242.root Elkies28.K28Z030.datum243.root Elkies28.K28Z030.datum244.root
    77659 77660 77661
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum242 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum242 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum242 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum243 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum243 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum243 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum244 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum244 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum244 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77661, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146626) =
      [(77659, 2), (77660, 2), (77661, 2)])

/-- Fully split scalar CSR row 146627, above 988693. -/
theorem row_146627 : ordinaryPi (FullData.A.row (146627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 988693) := ⟨Elkies28.K28Z030.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146627 : Fin 149155) 988693
    Elkies28.K28Z030.datum246.translatedRoot Elkies28.K28Z030.datum247.translatedRoot Elkies28.K28Z030.datum248.translatedRoot
    Elkies28.K28Z030.datum246.exponent Elkies28.K28Z030.datum247.exponent Elkies28.K28Z030.datum248.exponent
    Elkies28.K28Z030.datum246.root Elkies28.K28Z030.datum247.root Elkies28.K28Z030.datum248.root
    77663 77664 77665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum246 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum246 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum246 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum247 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum247 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum247 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum248 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum248 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum248 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146627) =
      [(77663, 2), (77664, 2), (77665, 2)])

/-- Fully split scalar CSR row 146628, above 988733. -/
theorem row_146628 : ordinaryPi (FullData.A.row (146628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 988733) := ⟨Elkies28.K28Z030.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146628 : Fin 149155) 988733
    Elkies28.K28Z030.datum250.translatedRoot Elkies28.K28Z030.datum251.translatedRoot Elkies28.K28Z030.datum252.translatedRoot
    Elkies28.K28Z030.datum250.exponent Elkies28.K28Z030.datum251.exponent Elkies28.K28Z030.datum252.exponent
    Elkies28.K28Z030.datum250.root Elkies28.K28Z030.datum251.root Elkies28.K28Z030.datum252.root
    77667 77668 77669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum250 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum250 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum250 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum251 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum251 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum251 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum252 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum252 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum252 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146628) =
      [(77667, 2), (77668, 2), (77669, 2)])

/-- Fully split scalar CSR row 146629, above 988909. -/
theorem row_146629 : ordinaryPi (FullData.A.row (146629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 988909) := ⟨Elkies28.K28Z030.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146629 : Fin 149155) 988909
    Elkies28.K28Z030.datum260.translatedRoot Elkies28.K28Z030.datum261.translatedRoot Elkies28.K28Z030.datum262.translatedRoot
    Elkies28.K28Z030.datum260.exponent Elkies28.K28Z030.datum261.exponent Elkies28.K28Z030.datum262.exponent
    Elkies28.K28Z030.datum260.root Elkies28.K28Z030.datum261.root Elkies28.K28Z030.datum262.root
    77677 77678 77679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum260 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum260 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum260 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum261 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum261 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum261 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum262 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum262 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum262 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146629) =
      [(77677, 2), (77678, 2), (77679, 2)])

/-- Fully split scalar CSR row 146630, above 988937. -/
theorem row_146630 : ordinaryPi (FullData.A.row (146630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 988937) := ⟨Elkies28.K28Z030.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146630 : Fin 149155) 988937
    Elkies28.K28Z030.datum263.translatedRoot Elkies28.K28Z030.datum264.translatedRoot Elkies28.K28Z030.datum265.translatedRoot
    Elkies28.K28Z030.datum263.exponent Elkies28.K28Z030.datum264.exponent Elkies28.K28Z030.datum265.exponent
    Elkies28.K28Z030.datum263.root Elkies28.K28Z030.datum264.root Elkies28.K28Z030.datum265.root
    77680 77681 77682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum263 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum263 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum263 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum264 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum264 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum264 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum265 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum265 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum265 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146630) =
      [(77680, 2), (77681, 2), (77682, 2)])

/-- Fully split scalar CSR row 146631, above 989059. -/
theorem row_146631 : ordinaryPi (FullData.A.row (146631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989059) := ⟨Elkies28.K28Z030.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146631 : Fin 149155) 989059
    Elkies28.K28Z030.datum269.translatedRoot Elkies28.K28Z030.datum270.translatedRoot Elkies28.K28Z030.datum271.translatedRoot
    Elkies28.K28Z030.datum269.exponent Elkies28.K28Z030.datum270.exponent Elkies28.K28Z030.datum271.exponent
    Elkies28.K28Z030.datum269.root Elkies28.K28Z030.datum270.root Elkies28.K28Z030.datum271.root
    77686 77687 77688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum269 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum269 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum269 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum270 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum270 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum270 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum271 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum271 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum271 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146631) =
      [(77686, 2), (77687, 2), (77688, 2)])

/-- Fully split scalar CSR row 146632, above 989173. -/
theorem row_146632 : ordinaryPi (FullData.A.row (146632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989173) := ⟨Elkies28.K28Z030.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146632 : Fin 149155) 989173
    Elkies28.K28Z030.datum274.translatedRoot Elkies28.K28Z030.datum275.translatedRoot Elkies28.K28Z030.datum276.translatedRoot
    Elkies28.K28Z030.datum274.exponent Elkies28.K28Z030.datum275.exponent Elkies28.K28Z030.datum276.exponent
    Elkies28.K28Z030.datum274.root Elkies28.K28Z030.datum275.root Elkies28.K28Z030.datum276.root
    77691 77692 77693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum274 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum274 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum274 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum275 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum275 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum275 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum276 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum276 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum276 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146632) =
      [(77691, 2), (77692, 2), (77693, 2)])

/-- Fully split scalar CSR row 146633, above 989249. -/
theorem row_146633 : ordinaryPi (FullData.A.row (146633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989249) := ⟨Elkies28.K28Z030.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146633 : Fin 149155) 989249
    Elkies28.K28Z030.datum279.translatedRoot Elkies28.K28Z030.datum280.translatedRoot Elkies28.K28Z030.datum281.translatedRoot
    Elkies28.K28Z030.datum279.exponent Elkies28.K28Z030.datum280.exponent Elkies28.K28Z030.datum281.exponent
    Elkies28.K28Z030.datum279.root Elkies28.K28Z030.datum280.root Elkies28.K28Z030.datum281.root
    77696 77697 77698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum279 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum279 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum279 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum280 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum280 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum280 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum281 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum281 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum281 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146633) =
      [(77696, 2), (77697, 2), (77698, 2)])

/-- Fully split scalar CSR row 146634, above 989309. -/
theorem row_146634 : ordinaryPi (FullData.A.row (146634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989309) := ⟨Elkies28.K28Z030.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146634 : Fin 149155) 989309
    Elkies28.K28Z030.datum284.translatedRoot Elkies28.K28Z030.datum285.translatedRoot Elkies28.K28Z030.datum286.translatedRoot
    Elkies28.K28Z030.datum284.exponent Elkies28.K28Z030.datum285.exponent Elkies28.K28Z030.datum286.exponent
    Elkies28.K28Z030.datum284.root Elkies28.K28Z030.datum285.root Elkies28.K28Z030.datum286.root
    77701 77702 77703
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum284 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum284 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum284 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum285 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum285 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum285 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum286 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum286 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum286 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77703, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146634) =
      [(77701, 2), (77702, 2), (77703, 2)])

/-- Fully split scalar CSR row 146635, above 989327. -/
theorem row_146635 : ordinaryPi (FullData.A.row (146635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989327) := ⟨Elkies28.K28Z030.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146635 : Fin 149155) 989327
    Elkies28.K28Z030.datum288.translatedRoot Elkies28.K28Z030.datum289.translatedRoot Elkies28.K28Z030.datum290.translatedRoot
    Elkies28.K28Z030.datum288.exponent Elkies28.K28Z030.datum289.exponent Elkies28.K28Z030.datum290.exponent
    Elkies28.K28Z030.datum288.root Elkies28.K28Z030.datum289.root Elkies28.K28Z030.datum290.root
    77705 77706 77707
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum288 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum288 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum288 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum289 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum289 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum289 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum290 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum290 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum290 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77707, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146635) =
      [(77705, 2), (77706, 2), (77707, 2)])

/-- Fully split scalar CSR row 146636, above 989381. -/
theorem row_146636 : ordinaryPi (FullData.A.row (146636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989381) := ⟨Elkies28.K28Z030.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146636 : Fin 149155) 989381
    Elkies28.K28Z030.datum293.translatedRoot Elkies28.K28Z030.datum294.translatedRoot Elkies28.K28Z030.datum295.translatedRoot
    Elkies28.K28Z030.datum293.exponent Elkies28.K28Z030.datum294.exponent Elkies28.K28Z030.datum295.exponent
    Elkies28.K28Z030.datum293.root Elkies28.K28Z030.datum294.root Elkies28.K28Z030.datum295.root
    77710 77711 77712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum293 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum293 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum293 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum294 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum294 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum294 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum295 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum295 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum295 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146636) =
      [(77710, 2), (77711, 2), (77712, 2)])

/-- Fully split scalar CSR row 146637, above 989411. -/
theorem row_146637 : ordinaryPi (FullData.A.row (146637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989411) := ⟨Elkies28.K28Z030.datum296.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146637 : Fin 149155) 989411
    Elkies28.K28Z030.datum296.translatedRoot Elkies28.K28Z030.datum297.translatedRoot Elkies28.K28Z030.datum298.translatedRoot
    Elkies28.K28Z030.datum296.exponent Elkies28.K28Z030.datum297.exponent Elkies28.K28Z030.datum298.exponent
    Elkies28.K28Z030.datum296.root Elkies28.K28Z030.datum297.root Elkies28.K28Z030.datum298.root
    77713 77714 77715
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum296 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum296 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum296 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum297 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum297 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum297 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum298 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum298 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum298 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77715, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146637) =
      [(77713, 2), (77714, 2), (77715, 2)])

/-- Fully split scalar CSR row 146638, above 989467. -/
theorem row_146638 : ordinaryPi (FullData.A.row (146638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989467) := ⟨Elkies28.K28Z030.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146638 : Fin 149155) 989467
    Elkies28.K28Z030.datum302.translatedRoot Elkies28.K28Z030.datum303.translatedRoot Elkies28.K28Z030.datum304.translatedRoot
    Elkies28.K28Z030.datum302.exponent Elkies28.K28Z030.datum303.exponent Elkies28.K28Z030.datum304.exponent
    Elkies28.K28Z030.datum302.root Elkies28.K28Z030.datum303.root Elkies28.K28Z030.datum304.root
    77719 77720 77721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum302 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum302 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum302 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum303 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum303 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum303 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum304 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum304 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum304 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146638) =
      [(77719, 2), (77720, 2), (77721, 2)])

/-- Fully split scalar CSR row 146639, above 989557. -/
theorem row_146639 : ordinaryPi (FullData.A.row (146639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989557) := ⟨Elkies28.K28Z030.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146639 : Fin 149155) 989557
    Elkies28.K28Z030.datum307.translatedRoot Elkies28.K28Z030.datum308.translatedRoot Elkies28.K28Z030.datum309.translatedRoot
    Elkies28.K28Z030.datum307.exponent Elkies28.K28Z030.datum308.exponent Elkies28.K28Z030.datum309.exponent
    Elkies28.K28Z030.datum307.root Elkies28.K28Z030.datum308.root Elkies28.K28Z030.datum309.root
    77724 77725 77726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum307 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum307 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum307 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum308 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum308 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum308 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum309 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum309 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum309 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146639) =
      [(77724, 2), (77725, 2), (77726, 2)])

/-- Fully split scalar CSR row 146640, above 989561. -/
theorem row_146640 : ordinaryPi (FullData.A.row (146640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989561) := ⟨Elkies28.K28Z030.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146640 : Fin 149155) 989561
    Elkies28.K28Z030.datum310.translatedRoot Elkies28.K28Z030.datum311.translatedRoot Elkies28.K28Z030.datum312.translatedRoot
    Elkies28.K28Z030.datum310.exponent Elkies28.K28Z030.datum311.exponent Elkies28.K28Z030.datum312.exponent
    Elkies28.K28Z030.datum310.root Elkies28.K28Z030.datum311.root Elkies28.K28Z030.datum312.root
    77727 77728 77729
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum310 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum310 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum310 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum311 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum311 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum311 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum312 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum312 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum312 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77729, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146640) =
      [(77727, 2), (77728, 2), (77729, 2)])

/-- Fully split scalar CSR row 146641, above 989887. -/
theorem row_146641 : ordinaryPi (FullData.A.row (146641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989887) := ⟨Elkies28.K28Z030.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146641 : Fin 149155) 989887
    Elkies28.K28Z030.datum328.translatedRoot Elkies28.K28Z030.datum329.translatedRoot Elkies28.K28Z030.datum330.translatedRoot
    Elkies28.K28Z030.datum328.exponent Elkies28.K28Z030.datum329.exponent Elkies28.K28Z030.datum330.exponent
    Elkies28.K28Z030.datum328.root Elkies28.K28Z030.datum329.root Elkies28.K28Z030.datum330.root
    77745 77746 77747
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum328 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum328 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum328 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum329 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum329 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum329 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum330 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum330 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum330 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77747, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146641) =
      [(77745, 2), (77746, 2), (77747, 2)])

/-- Fully split scalar CSR row 146642, above 989917. -/
theorem row_146642 : ordinaryPi (FullData.A.row (146642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989917) := ⟨Elkies28.K28Z030.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146642 : Fin 149155) 989917
    Elkies28.K28Z030.datum331.translatedRoot Elkies28.K28Z030.datum332.translatedRoot Elkies28.K28Z030.datum333.translatedRoot
    Elkies28.K28Z030.datum331.exponent Elkies28.K28Z030.datum332.exponent Elkies28.K28Z030.datum333.exponent
    Elkies28.K28Z030.datum331.root Elkies28.K28Z030.datum332.root Elkies28.K28Z030.datum333.root
    77748 77749 77750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum331 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum331 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum331 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum332 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum332 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum332 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum333 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum333 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum333 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146642) =
      [(77748, 2), (77749, 2), (77750, 2)])

/-- Fully split scalar CSR row 146643, above 989939. -/
theorem row_146643 : ordinaryPi (FullData.A.row (146643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989939) := ⟨Elkies28.K28Z030.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146643 : Fin 149155) 989939
    Elkies28.K28Z030.datum335.translatedRoot Elkies28.K28Z030.datum336.translatedRoot Elkies28.K28Z030.datum337.translatedRoot
    Elkies28.K28Z030.datum335.exponent Elkies28.K28Z030.datum336.exponent Elkies28.K28Z030.datum337.exponent
    Elkies28.K28Z030.datum335.root Elkies28.K28Z030.datum336.root Elkies28.K28Z030.datum337.root
    77752 77753 77754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum335 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum335 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum335 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum336 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum336 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum336 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum337 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum337 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum337 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146643) =
      [(77752, 2), (77753, 2), (77754, 2)])

/-- Fully split scalar CSR row 146644, above 989999. -/
theorem row_146644 : ordinaryPi (FullData.A.row (146644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 989999) := ⟨Elkies28.K28Z030.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146644 : Fin 149155) 989999
    Elkies28.K28Z030.datum340.translatedRoot Elkies28.K28Z030.datum341.translatedRoot Elkies28.K28Z030.datum342.translatedRoot
    Elkies28.K28Z030.datum340.exponent Elkies28.K28Z030.datum341.exponent Elkies28.K28Z030.datum342.exponent
    Elkies28.K28Z030.datum340.root Elkies28.K28Z030.datum341.root Elkies28.K28Z030.datum342.root
    77757 77758 77759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum340 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum340 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum340 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum341 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum341 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum341 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum342 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum342 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum342 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146644) =
      [(77757, 2), (77758, 2), (77759, 2)])

/-- Fully split scalar CSR row 146645, above 990151. -/
theorem row_146645 : ordinaryPi (FullData.A.row (146645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 990151) := ⟨Elkies28.K28Z030.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146645 : Fin 149155) 990151
    Elkies28.K28Z030.datum346.translatedRoot Elkies28.K28Z030.datum347.translatedRoot Elkies28.K28Z030.datum348.translatedRoot
    Elkies28.K28Z030.datum346.exponent Elkies28.K28Z030.datum347.exponent Elkies28.K28Z030.datum348.exponent
    Elkies28.K28Z030.datum346.root Elkies28.K28Z030.datum347.root Elkies28.K28Z030.datum348.root
    77763 77764 77765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum346 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum346 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum346 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum347 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum347 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum347 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum348 ∈ Elkies28.K28C388.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum348 ∈ Elkies28.K28T00N048.rawData := by
        rw [Elkies28.K28T00N048.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum348 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z030.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨77765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146645) =
      [(77763, 2), (77764, 2), (77765, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
