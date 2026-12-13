import K28UnitIndexBounds

open NumberField

namespace Elkies28.K28UnitIndexRange

/-- The regulator of a family is nonnegative, including the rank-deficient case. -/
theorem regOfFamily_nonneg {K : Type*} [Field K] [NumberField K]
    (v : Fin (Units.rank K) → (𝓞 K)ˣ) : 0 ≤ Units.regOfFamily v := by
  by_cases hv : Units.IsMaxRank v
  · exact (Units.regOfFamily_pos hv).le
  · rw [Units.regOfFamily_eq_zero hv]

/-- A genuine finite-rank family whose closure has finite index has positive
family regulator. -/
theorem regOfFamily_pos_of_index_ne_zero {K : Type*} [Field K] [NumberField K]
    (v : Fin (Units.rank K) → (𝓞 K)ˣ)
    (hi : (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index ≠ 0) :
    0 < Units.regOfFamily v := by
  apply Units.regOfFamily_pos
  rw [Units.isMaxRank_iff_closure_finiteIndex]
  apply (Units.finiteIndex_iff_sup_torsion_finiteIndex _).mpr
  rw [Subgroup.finiteIndex_iff]
  exact hi

/-- The natural unit index has a nonnegative real cast, with no rank hypothesis. -/
theorem unit_index_cast_nonneg {K : Type*} [Field K] [NumberField K]
    (v : Fin (Units.rank K) → (𝓞 K)ˣ) :
    (0 : ℝ) ≤ (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index :=
  Nat.cast_nonneg _

/-- Positivity of the real index cast for a finite-index genuine family. -/
theorem unit_index_cast_pos {K : Type*} [Field K] [NumberField K]
    (v : Fin (Units.rank K) → (𝓞 K)ˣ)
    (hi : (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index ≠ 0) :
    (0 : ℝ) < (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index := by
  exact_mod_cast Nat.pos_of_ne_zero hi

/-- Strict class-ratio lower bound from an upper bound on the chosen-family
regulator and the equality of the regulator ratio with the unit index. -/
theorem class_ratio_gt_of_unit_regulator_upper
    {K : Type*} [Field K] [NumberField K] {n q : ℕ}
    (v : Fin (Units.rank K) → (𝓞 K)ˣ) (HLo U : ℝ)
    (hClass : classNumber K = n * q)
    (hRUreg : Units.regOfFamily v < U)
    (hl : HLo < 4 * (classNumber K : ℝ) * Units.regulator K)
    (hL : 0 < HLo)
    (hI : 0 < (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index) :
    HLo * (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index <
      4 * n * U * q := by
  have hreg := Units.regulator_pos K
  have hIU := Units.regOfFamily_div_regulator v
  rw [hClass] at hl
  push_cast at hl ⊢
  have hqpos : 0 < q := by
    by_contra hq
    rw [Nat.not_lt, Nat.le_zero] at hq
    subst q
    simp at hl
    nlinarith [mul_pos (show (0 : ℝ) < 4 by norm_num) hreg]
  have hrq : 0 < (q : ℝ) * Units.regulator K :=
    mul_pos (by exact_mod_cast hqpos) hreg
  have hqstrict : (q : ℝ) * Units.regulator K * Units.regOfFamily v <
      (q : ℝ) * Units.regulator K * U :=
    mul_lt_mul_of_pos_left hRUreg hrq
  have hIreal : (0 : ℝ) < (Subgroup.closure (Set.range v) ⊔
      Units.torsion K).index := by exact_mod_cast hI
  have hmul := mul_lt_mul_of_pos_left hl hIreal
  have hid : (Units.regOfFamily v) =
      Units.regulator K * (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index := by
    apply (div_eq_iff hreg.ne').mp at hIU
    nlinarith [hIU]
  nlinarith [hmul, hqstrict]

/-- Explicit quotient lower bound on the class-number multiplier. -/
theorem class_multiplier_gt_ratio_of_unit_regulator_upper
    {K : Type*} [Field K] [NumberField K] {n q : ℕ} (hn : 0 < n)
    (v : Fin (Units.rank K) → (𝓞 K)ˣ) (HLo U : ℝ)
    (hClass : classNumber K = n * q)
    (hRUreg : Units.regOfFamily v < U)
    (hl : HLo < 4 * (classNumber K : ℝ) * Units.regulator K)
    (hL : 0 < HLo)
    (hI : 0 < (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index) :
    HLo * (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index /
      (4 * (n : ℝ) * U) < (q : ℝ) := by
  have hratio := class_ratio_gt_of_unit_regulator_upper v HLo U hClass hRUreg hl hL hI
  have hRU0 := lt_of_le_of_lt (regOfFamily_nonneg v) hRUreg
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < 4 * (n : ℝ) * U := by positivity
  apply (div_lt_iff₀ hden).2
  nlinarith [hratio]

/-- Integer lower bound in the exact class-number factorization. -/
theorem ceil_le_of_class_ratio_gt_of_unit_regulator_upper
    {K : Type*} [Field K] [NumberField K] {n q : ℕ} (hn : 0 < n)
    (v : Fin (Units.rank K) → (𝓞 K)ˣ) (HLo U : ℝ)
    (hClass : classNumber K = n * q)
    (hRUreg : Units.regOfFamily v < U)
    (hl : HLo < 4 * (classNumber K : ℝ) * Units.regulator K)
    (hL : 0 < HLo)
    (hI : 0 < (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index) :
    ⌈HLo * (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index /
      (4 * n * U)⌉₊ ≤ q := by
  have hratio := class_ratio_gt_of_unit_regulator_upper v HLo U hClass hRUreg hl hL hI
  have hden : 0 < 4 * (n : ℝ) * U := by
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    have hRU0 := lt_of_le_of_lt (regOfFamily_nonneg v) hRUreg
    positivity
  have hlt : HLo * (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index /
      (4 * n * U) < q := (div_lt_iff₀ hden).2 (by nlinarith [hratio])
  have hceil_real : (⌈HLo * (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index /
      (4 * n * U)⌉₊ : ℝ) < q + 1 := by
    calc
      _ < HLo * (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index /
          (4 * n * U) + 1 := Nat.ceil_lt_add_one (div_nonneg
            (mul_nonneg hL.le (Nat.cast_nonneg _)) hden.le)
      _ < q + 1 := by linarith
  exact_mod_cast (Nat.lt_succ_iff.mp (by exact_mod_cast hceil_real))

/-- If the chosen family is saturated, the strict inequality bounds `q` from
below without an index factor. -/
theorem saturated_class_ratio_gt
    {K : Type*} [Field K] [NumberField K] {n q : ℕ}
    (v : Fin (Units.rank K) → (𝓞 K)ˣ) (HLo U : ℝ)
    (hClass : classNumber K = n * q)
    (hRUreg : Units.regOfFamily v < U)
    (hl : HLo < 4 * (classNumber K : ℝ) * Units.regulator K)
    (hL : 0 < HLo)
    (hI : (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index = 1) :
    HLo < 4 * n * U * q := by
  simpa [hI] using class_ratio_gt_of_unit_regulator_upper v HLo U hClass hRUreg hl hL
    (by omega : 0 < (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index)

/-- The integer lower half of the saturated range. -/
theorem saturated_ceil_le
    {K : Type*} [Field K] [NumberField K] {n q : ℕ} (hn : 0 < n)
    (v : Fin (Units.rank K) → (𝓞 K)ˣ) (HLo U : ℝ)
    (hClass : classNumber K = n * q)
    (hRUreg : Units.regOfFamily v < U)
    (hl : HLo < 4 * (classNumber K : ℝ) * Units.regulator K)
    (hL : 0 < HLo)
    (hI : (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index = 1) :
    ⌈HLo / (4 * n * U)⌉₊ ≤ q := by
  simpa [hI] using ceil_le_of_class_ratio_gt_of_unit_regulator_upper hn v HLo U hClass
    hRUreg hl hL (by omega : 0 < (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index)

/-- Convert a strict real bound into a natural-floor upper bound. -/
theorem le_floor_of_natCast_lt {a : ℝ} {q : ℕ} (h : (q : ℝ) < a) :
    q ≤ ⌊a⌋₊ := by
  have hlt : (q : ℝ) < (⌊a⌋₊ : ℝ) + 1 := h.trans (Nat.lt_floor_add_one a)
  exact_mod_cast (Nat.lt_succ_iff.mp (by exact_mod_cast hlt))

/-- Integer upper bound using a lower bound on the regulator of a saturated
family.  Saturation is essential: in general the family regulator is `I` times
the true regulator. -/
theorem le_floor_of_saturated_regulator_lower
    {K : Type*} [Field K] [NumberField K] {n q : ℕ}
    (v : Fin (Units.rank K) → (𝓞 K)ˣ) (HHi L : ℝ)
    (hClass : classNumber K = n * q)
    (hRL : L < Units.regOfFamily v)
    (hUpper : 4 * (classNumber K : ℝ) * Units.regulator K < HHi)
    (hI : (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index = 1)
    (hn : 0 < n) (hL : 0 < L) :
    q ≤ ⌊HHi / (4 * n * L)⌋₊ := by
  apply le_floor_of_natCast_lt
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < 4 * (n : ℝ) * L := by positivity
  apply (lt_div_iff₀ hden).2
  have hid := Units.regOfFamily_div_regulator v
  rw [hI, Nat.cast_one, div_eq_one_iff_eq (Units.regulator_ne_zero K)] at hid
  rw [hClass] at hUpper
  push_cast at hUpper ⊢
  have hRLR : L < Units.regulator K := by rwa [hid] at hRL
  calc
    (q : ℝ) * (4 * (n : ℝ) * L) = 4 * ((n : ℝ) * q) * L := by ring
    _ < 4 * ((n : ℝ) * q) * Units.regulator K := by
      apply mul_lt_mul_of_pos_left hRLR
      have hqreal : (0 : ℝ) < q := by
        have hhq : 0 < classNumber K := classNumber_pos K
        rw [hClass] at hhq
        have hnq : 0 < n * q := by omega
        have hq : 0 < q := Nat.pos_of_mul_pos_left hnq
        exact_mod_cast hq
      positivity
    _ < HHi := hUpper

/-- Separate index lower bound, requiring neither saturation nor an exact
class-number factorization. -/
theorem class_index_lower_of_unit_regulator_upper
    {K : Type*} [Field K] [NumberField K]
    (v : Fin (Units.rank K) → (𝓞 K)ˣ) (HLo U : ℝ)
    (hRU : Units.regOfFamily v < U)
    (hL : 0 < HLo)
    (hRL : HLo < Units.regOfFamily v)
    (hR : (classNumber K : ℝ) * Units.regulator K < U) :
    HLo / U < (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index := by
  have hbound := K28IndexArithmetic.integer_index_mul_lower_of_analytic_bounds
    v 1 Nat.zero_lt_one HLo U hL hRL hR (by simp)
  have hU : 0 < U := lt_of_le_of_lt (regOfFamily_nonneg v) hRU
  apply (div_lt_iff₀ hU).2
  simpa [mul_comm] using hbound

/-- Exact binary-power specialization: the extra factor is four times `2^20`,
not four times an additional exponent or another square. -/
theorem binary_power_class_ratio_gt
    {K : Type*} [Field K] [NumberField K] {q : ℕ}
    (v : Fin (Units.rank K) → (𝓞 K)ˣ) (HLo U : ℝ)
    (hClass : classNumber K = ((1 : ℕ) <<< 20) * q)
    (hRU : Units.regOfFamily v < U)
    (hClassLower : HLo < 4 * (classNumber K : ℝ) * Units.regulator K)
    (hL : 0 < HLo)
    (hI : 0 < (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index) :
    HLo * (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index <
      4 * (2 ^ 20 : ℕ) * U * q := by
  have hClass' : classNumber K = 2 ^ 20 * q := by
    norm_num [Nat.shiftLeft_eq] at hClass
    exact hClass
  exact class_ratio_gt_of_unit_regulator_upper (n := 2 ^ 20) v HLo U hClass' hRU hClassLower hL hI

/-- Saturated binary-power lower half of the integer range. -/
theorem binary_power_saturated_ceil_le
    {K : Type*} [Field K] [NumberField K] {q : ℕ}
    (v : Fin (Units.rank K) → (𝓞 K)ˣ) (HLo U : ℝ)
    (hClass : classNumber K = ((1 : ℕ) <<< 20) * q)
    (hRU : Units.regOfFamily v < U)
    (hClassLower : HLo < 4 * (classNumber K : ℝ) * Units.regulator K)
    (hL : 0 < HLo)
    (hI : (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index = 1) :
    ⌈HLo / (4 * (2 ^ 20 : ℕ) * U)⌉₊ ≤ q := by
  have hClass' : classNumber K = 2 ^ 20 * q := by
    norm_num [Nat.shiftLeft_eq] at hClass
    exact hClass
  exact saturated_ceil_le (n := 2 ^ 20) (by positivity : 0 < (2 : ℕ) ^ 20)
    v HLo U hClass' hRU hClassLower hL hI

/-- Saturated binary-power upper half of the integer range. -/
theorem binary_power_saturated_le_floor
    {K : Type*} [Field K] [NumberField K] {q : ℕ}
    (v : Fin (Units.rank K) → (𝓞 K)ˣ) (HHi L : ℝ)
    (hClass : classNumber K = ((1 : ℕ) <<< 20) * q)
    (hRL : L < Units.regOfFamily v)
    (hUpper : 4 * (classNumber K : ℝ) * Units.regulator K < HHi)
    (hI : (Subgroup.closure (Set.range v) ⊔ Units.torsion K).index = 1)
    (hL : 0 < L) :
    q ≤ ⌊HHi / (4 * (2 ^ 20 : ℕ) * L)⌋₊ := by
  have hClass' : classNumber K = 2 ^ 20 * q := by
    norm_num [Nat.shiftLeft_eq] at hClass
    exact hClass
  exact le_floor_of_saturated_regulator_lower (n := 2 ^ 20)
    v HHi L hClass' hRL hUpper hI (by positivity : 0 < (2 : ℕ) ^ 20) hL

#print sig Elkies28.K28UnitIndexRange.unit_index_cast_nonneg
#print sig Elkies28.K28UnitIndexRange.unit_index_cast_pos
#print sig Elkies28.K28UnitIndexRange.regOfFamily_nonneg
#print sig Elkies28.K28UnitIndexRange.regOfFamily_pos_of_index_ne_zero
#print sig Elkies28.K28UnitIndexRange.class_ratio_gt_of_unit_regulator_upper
#print sig Elkies28.K28UnitIndexRange.class_multiplier_gt_ratio_of_unit_regulator_upper
#print sig Elkies28.K28UnitIndexRange.ceil_le_of_class_ratio_gt_of_unit_regulator_upper
#print axioms Elkies28.K28UnitIndexRange.unit_index_cast_nonneg
#print axioms Elkies28.K28UnitIndexRange.unit_index_cast_pos
#print sig Elkies28.K28UnitIndexRange.saturated_class_ratio_gt
#print sig Elkies28.K28UnitIndexRange.saturated_ceil_le
#print sig Elkies28.K28UnitIndexRange.le_floor_of_natCast_lt
#print sig Elkies28.K28UnitIndexRange.le_floor_of_saturated_regulator_lower
#print sig Elkies28.K28UnitIndexRange.class_index_lower_of_unit_regulator_upper
#print sig Elkies28.K28UnitIndexRange.binary_power_class_ratio_gt
#print sig Elkies28.K28UnitIndexRange.binary_power_saturated_ceil_le
#print sig Elkies28.K28UnitIndexRange.binary_power_saturated_le_floor
#print axioms Elkies28.K28UnitIndexRange.regOfFamily_nonneg
#print axioms Elkies28.K28UnitIndexRange.regOfFamily_pos_of_index_ne_zero
#print axioms Elkies28.K28UnitIndexRange.class_ratio_gt_of_unit_regulator_upper
#print axioms Elkies28.K28UnitIndexRange.class_multiplier_gt_ratio_of_unit_regulator_upper
#print axioms Elkies28.K28UnitIndexRange.ceil_le_of_class_ratio_gt_of_unit_regulator_upper
#print axioms Elkies28.K28UnitIndexRange.saturated_class_ratio_gt
#print axioms Elkies28.K28UnitIndexRange.saturated_ceil_le
#print axioms Elkies28.K28UnitIndexRange.le_floor_of_natCast_lt
#print axioms Elkies28.K28UnitIndexRange.le_floor_of_saturated_regulator_lower
#print axioms Elkies28.K28UnitIndexRange.class_index_lower_of_unit_regulator_upper
#print axioms Elkies28.K28UnitIndexRange.binary_power_class_ratio_gt
#print axioms Elkies28.K28UnitIndexRange.binary_power_saturated_ceil_le
#print axioms Elkies28.K28UnitIndexRange.binary_power_saturated_le_floor
assert_axioms_only Elkies28.K28UnitIndexRange.unit_index_cast_nonneg
  Elkies28.K28UnitIndexRange.unit_index_cast_pos
  Elkies28.K28UnitIndexRange.regOfFamily_nonneg
  Elkies28.K28UnitIndexRange.regOfFamily_pos_of_index_ne_zero
  Elkies28.K28UnitIndexRange.class_ratio_gt_of_unit_regulator_upper
  Elkies28.K28UnitIndexRange.class_multiplier_gt_ratio_of_unit_regulator_upper
  Elkies28.K28UnitIndexRange.ceil_le_of_class_ratio_gt_of_unit_regulator_upper
  Elkies28.K28UnitIndexRange.saturated_class_ratio_gt
  Elkies28.K28UnitIndexRange.saturated_ceil_le
  Elkies28.K28UnitIndexRange.le_floor_of_natCast_lt
  Elkies28.K28UnitIndexRange.le_floor_of_saturated_regulator_lower
  Elkies28.K28UnitIndexRange.class_index_lower_of_unit_regulator_upper
  Elkies28.K28UnitIndexRange.binary_power_class_ratio_gt
  Elkies28.K28UnitIndexRange.binary_power_saturated_ceil_le
  Elkies28.K28UnitIndexRange.binary_power_saturated_le_floor

end Elkies28.K28UnitIndexRange
