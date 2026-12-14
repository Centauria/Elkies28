-- Generated independently by scripts/non-scalar/generate_lookup.py; do not edit.
-- Ordinary columns in signed CSR row 16; coordinates are zero-based.
import K28RawPrimeLookupFinal

namespace Elkies28.NonScalar.GeneratedLookup.Row00016

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Retained 19 maps to original 19; CSR exponent 1. -/
theorem keep_00019 : FullData.keep ⟨19, by decide⟩ = ⟨19, by decide⟩ := by
  decide +kernel

/-- Original 19: p = 41, raw root = 21, raw block offset 19. -/
theorem ordinaryPrime_00019 :
    K28OrdinaryPresentation.ordinaryPrime ⟨19, by decide⟩ =
      Elkies28.K28R000.datum004.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨19, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨19, by decide⟩) =
    Elkies28.K28R000.datum004.primeIdeal
  rw [keep_00019]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨19, by decide⟩ (by decide)

/-- Retained 24 maps to original 24; CSR exponent 1. -/
theorem keep_00024 : FullData.keep ⟨24, by decide⟩ = ⟨24, by decide⟩ := by
  decide +kernel

/-- Original 24: p = 59, raw root = 58, raw block offset 24. -/
theorem ordinaryPrime_00024 :
    K28OrdinaryPresentation.ordinaryPrime ⟨24, by decide⟩ =
      Elkies28.K28R000.datum009.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨24, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨24, by decide⟩) =
    Elkies28.K28R000.datum009.primeIdeal
  rw [keep_00024]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨24, by decide⟩ (by decide)

/-- Retained 60 maps to original 60; CSR exponent 1. -/
theorem keep_00060 : FullData.keep ⟨60, by decide⟩ = ⟨60, by decide⟩ := by
  decide +kernel

/-- Original 60: p = 269, raw root = 115, raw block offset 60. -/
theorem ordinaryPrime_00060 :
    K28OrdinaryPresentation.ordinaryPrime ⟨60, by decide⟩ =
      Elkies28.K28R000.datum045.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨60, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨60, by decide⟩) =
    Elkies28.K28R000.datum045.primeIdeal
  rw [keep_00060]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨60, by decide⟩ (by decide)

/-- Retained 131 maps to original 131; CSR exponent 1. -/
theorem keep_00131 : FullData.keep ⟨131, by decide⟩ = ⟨131, by decide⟩ := by
  decide +kernel

/-- Original 131: p = 659, raw root = 229, raw block offset 131. -/
theorem ordinaryPrime_00131 :
    K28OrdinaryPresentation.ordinaryPrime ⟨131, by decide⟩ =
      Elkies28.K28R000.datum116.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨131, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨131, by decide⟩) =
    Elkies28.K28R000.datum116.primeIdeal
  rw [keep_00131]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨131, by decide⟩ (by decide)

/-- Retained 170 maps to original 170; CSR exponent 1. -/
theorem keep_00170 : FullData.keep ⟨170, by decide⟩ = ⟨170, by decide⟩ := by
  decide +kernel

/-- Original 170: p = 907, raw root = 434, raw block offset 170. -/
theorem ordinaryPrime_00170 :
    K28OrdinaryPresentation.ordinaryPrime ⟨170, by decide⟩ =
      Elkies28.K28R000.datum155.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨170, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨170, by decide⟩) =
    Elkies28.K28R000.datum155.primeIdeal
  rw [keep_00170]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨170, by decide⟩ (by decide)

/-- Retained 326 maps to original 326; CSR exponent 1. -/
theorem keep_00326 : FullData.keep ⟨326, by decide⟩ = ⟨326, by decide⟩ := by
  decide +kernel

/-- Original 326: p = 2113, raw root = 1997, raw block offset 126. -/
theorem ordinaryPrime_00326 :
    K28OrdinaryPresentation.ordinaryPrime ⟨326, by decide⟩ =
      Elkies28.K28R001.datum111.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨126, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨326, by decide⟩) =
    Elkies28.K28R001.datum111.primeIdeal
  rw [keep_00326]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨326, by decide⟩ (by decide)

/-- Retained 337 maps to original 337; CSR exponent 1. -/
theorem keep_00337 : FullData.keep ⟨337, by decide⟩ = ⟨337, by decide⟩ := by
  decide +kernel

/-- Original 337: p = 2267, raw root = 2170, raw block offset 137. -/
theorem ordinaryPrime_00337 :
    K28OrdinaryPresentation.ordinaryPrime ⟨337, by decide⟩ =
      Elkies28.K28R001.datum122.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum122 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨137, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum122 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum122 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum122 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum122 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨337, by decide⟩) =
    Elkies28.K28R001.datum122.primeIdeal
  rw [keep_00337]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨337, by decide⟩ (by decide)

/-- Retained 523 maps to original 523; CSR exponent 1. -/
theorem keep_00523 : FullData.keep ⟨523, by decide⟩ = ⟨523, by decide⟩ := by
  decide +kernel

/-- Original 523: p = 3823, raw root = 3358, raw block offset 123. -/
theorem ordinaryPrime_00523 :
    K28OrdinaryPresentation.ordinaryPrime ⟨523, by decide⟩ =
      Elkies28.K28R002.datum108.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum108 ∈ Elkies28.K28C002.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨123, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum108 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum108 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum108 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum108 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨523, by decide⟩) =
    Elkies28.K28R002.datum108.primeIdeal
  rw [keep_00523]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨523, by decide⟩ (by decide)

/-- Retained 704 maps to original 704; CSR exponent 1. -/
theorem keep_00704 : FullData.keep ⟨704, by decide⟩ = ⟨704, by decide⟩ := by
  decide +kernel

/-- Original 704: p = 5437, raw root = 661, raw block offset 104. -/
theorem ordinaryPrime_00704 :
    K28OrdinaryPresentation.ordinaryPrime ⟨704, by decide⟩ =
      Elkies28.K28R003.datum089.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum089 ∈ Elkies28.K28C003.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨104, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum089 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum089 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum089 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum089 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨704, by decide⟩) =
    Elkies28.K28R003.datum089.primeIdeal
  rw [keep_00704]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨704, by decide⟩ (by decide)

/-- Retained 743 maps to original 743; CSR exponent 1. -/
theorem keep_00743 : FullData.keep ⟨743, by decide⟩ = ⟨743, by decide⟩ := by
  decide +kernel

/-- Original 743: p = 5827, raw root = 2741, raw block offset 143. -/
theorem ordinaryPrime_00743 :
    K28OrdinaryPresentation.ordinaryPrime ⟨743, by decide⟩ =
      Elkies28.K28R003.datum128.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum128 ∈ Elkies28.K28C003.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨143, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum128 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum128 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum128 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum128 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨743, by decide⟩) =
    Elkies28.K28R003.datum128.primeIdeal
  rw [keep_00743]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨743, by decide⟩ (by decide)

/-- Retained 1614 maps to original 1614; CSR exponent 1. -/
theorem keep_01614 : FullData.keep ⟨1614, by decide⟩ = ⟨1614, by decide⟩ := by
  decide +kernel

/-- Original 1614: p = 13697, raw root = 12725, raw block offset 14. -/
theorem ordinaryPrime_01614 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1614, by decide⟩ =
      Elkies28.K28R007.datum199.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum199 ∈ Elkies28.K28C008.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨14, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum199 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum199 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum199 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R007.datum199 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1614, by decide⟩) =
    Elkies28.K28R007.datum199.primeIdeal
  rw [keep_01614]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1614, by decide⟩ (by decide)

/-- Retained 4455 maps to original 4455; CSR exponent 1. -/
theorem keep_04455 : FullData.keep ⟨4455, by decide⟩ = ⟨4455, by decide⟩ := by
  decide +kernel

/-- Original 4455: p = 43543, raw root = 6547, raw block offset 55. -/
theorem ordinaryPrime_04455 :
    K28OrdinaryPresentation.ordinaryPrime ⟨4455, by decide⟩ =
      Elkies28.K28R022.datum040.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum040 ∈ Elkies28.K28C022.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨55, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum040 ∈ Elkies28.K28T00N002.rawData := by
    rw [Elkies28.K28T00N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum040 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum040 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum040 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨4455, by decide⟩) =
    Elkies28.K28R022.datum040.primeIdeal
  rw [keep_04455]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨4455, by decide⟩ (by decide)

/-- Retained 10860 maps to original 10860; CSR exponent 1. -/
theorem keep_10860 : FullData.keep ⟨10860, by decide⟩ = ⟨10860, by decide⟩ := by
  decide +kernel

/-- Original 10860: p = 115151, raw root = 73178, raw block offset 60. -/
theorem ordinaryPrime_10860 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10860, by decide⟩ =
      Elkies28.K28R054.datum043.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28C054.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨60, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28T00N006.rawData := by
    rw [Elkies28.K28T00N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10860, by decide⟩) =
    Elkies28.K28R054.datum043.primeIdeal
  rw [keep_10860]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10860, by decide⟩ (by decide)

/-- Retained 16025 maps to original 16025; CSR exponent 1. -/
theorem keep_16025 : FullData.keep ⟨16025, by decide⟩ = ⟨16025, by decide⟩ := by
  decide +kernel

/-- Original 16025: p = 175013, raw root = 102453, raw block offset 25. -/
theorem ordinaryPrime_16025 :
    K28OrdinaryPresentation.ordinaryPrime ⟨16025, by decide⟩ =
      Elkies28.K28R080.datum008.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28C080.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨25, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28T00N010.rawData := by
    rw [Elkies28.K28T00N010.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨16025, by decide⟩) =
    Elkies28.K28R080.datum008.primeIdeal
  rw [keep_16025]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨16025, by decide⟩ (by decide)

/-- Retained 25010 maps to original 25010; CSR exponent 1. -/
theorem keep_25010 : FullData.keep ⟨25010, by decide⟩ = ⟨25010, by decide⟩ := by
  decide +kernel

/-- Original 25010: p = 287059, raw root = 231979, raw block offset 10. -/
theorem ordinaryPrime_25010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨25010, by decide⟩ =
      Elkies28.K28Q018.datum393.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum393 ∈ Elkies28.K28C125.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum393 ∈ Elkies28.K28T00N015.rawData := by
    rw [Elkies28.K28T00N015.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum393 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum393 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum393 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨25010, by decide⟩) =
    Elkies28.K28Q018.datum393.primeIdeal
  rw [keep_25010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨25010, by decide⟩ (by decide)

end
end Elkies28.NonScalar.GeneratedLookup.Row00016
