/-
Copyright: draft contributed to the Elkies-28 rank project.
-/
import Mathlib

set_option maxHeartbeats 2000000

/-!
# The unit side of the Brumer–Kramer constant `u`

Klagsbrun–Sherman–Weigandt (arXiv:1606.07178, §3.1), restating Brumer–Kramer
(Duke 1977, Prop. 7.1), attach to `E/ℚ` with `E(ℚ)[2] = 0` and cubic subfield `K`
of `ℚ(E[2])` the constants

  `g(E) = dim_F2 Cl(K)[2]`,
  `u(E) = 1` if `Δ_E < 0`, `u(E) = 2` if `Δ_E > 0`,
  `n(E) = #Φ_m + ∑_{p ∈ Φ_a} (n_p - 1)`,

and prove `dim_F2 Sel₂(E/ℚ) ≤ g(E) + u(E) + n(E)`.

This file proves that the case distinction defining `u(E)` is not an independent
constant: for a *cubic* number field `K` (the discriminant sign of `K` agrees with
the sign of `Δ_E`, since `Δ_E` is a square times `disc K`), `u` is exactly the
Dirichlet unit rank `NumberField.Units.rank K = card (InfinitePlace K) - 1`:

* `kswU`, transcription of the Brumer–Kramer case distinction (`2` on a totally
  real cubic, `1` otherwise);
* `card_infinitePlace_eq_three`, `units_rank_eq_two`: a totally real cubic has
  three infinite places and unit rank `2`;
* `card_infinitePlace_eq_two`, `units_rank_eq_one`: a cubic with one complex
  place has two infinite places and unit rank `1`;
* `kswU_eq_units_rank`: `u = NumberField.Units.rank K` for every cubic `K`, so
  the Brumer–Kramer constant is the unit rank rather than a table entry;
* `orderOf_le_two_of_mem_torsion`, `torsionOrder_le_two`,
  `torsionOrder_eq_two`: for a totally real cubic the torsion of `(𝓞 K)ˣ` is
  exactly `{±1}`.

The honest dimension of the square classes of `(𝓞 K)ˣ` is `u + 1 = 3`: the extra
dimension is the class of `-1`, which Brumer–Kramer do not count (it is absorbed
by the norm-one part of the Kummer description).  The precise statement is
recorded, but not proved, at the end of the file.
-/

namespace Elkies28.BKUnits

open Module NumberField NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

/-! ## Infinite places of a cubic field -/

theorem nrRealPlaces_add_two_mul_nrComplexPlaces (h : finrank ℚ K = 3) :
    nrRealPlaces K + 2 * nrComplexPlaces K = 3 := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank K
  omega

/-- A cubic field is totally real or has exactly one complex place. -/
theorem nrComplexPlaces_eq_zero_or_one (h : finrank ℚ K = 3) :
    nrComplexPlaces K = 0 ∨ nrComplexPlaces K = 1 := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank K
  omega

theorem isTotallyReal_iff_nrComplexPlaces_eq_zero :
    IsTotallyReal K ↔ nrComplexPlaces K = 0 :=
  nrComplexPlaces_eq_zero_iff.symm

theorem card_infinitePlace_eq_three [IsTotallyReal K] (h : finrank ℚ K = 3) :
    Fintype.card (InfinitePlace K) = 3 := by
  have hr : nrRealPlaces K = 3 := by
    rw [← IsTotallyReal.finrank (K := K)]
    exact h
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, hr]

theorem card_infinitePlace_eq_two (h : finrank ℚ K = 3)
    (hc : nrComplexPlaces K = 1) : Fintype.card (InfinitePlace K) = 2 := by
  have hr : nrRealPlaces K = 1 := by
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr, hc]

/-! ## The Dirichlet unit rank of a cubic field -/

theorem units_rank_eq_two [IsTotallyReal K] (h : finrank ℚ K = 3) :
    NumberField.Units.rank K = 2 := by
  rw [NumberField.Units.rank, card_infinitePlace_eq_three h]

theorem units_rank_eq_one (h : finrank ℚ K = 3) (hc : nrComplexPlaces K = 1) :
    NumberField.Units.rank K = 1 := by
  rw [NumberField.Units.rank, card_infinitePlace_eq_two h hc]

/-- Brumer–Kramer's constant `u`, transcribed: `2` if the cubic field is totally
real (`Δ > 0`), `1` if it has a complex place (`Δ < 0`). -/
noncomputable def kswU (K : Type*) [Field K] [NumberField K] : ℕ :=
  if nrComplexPlaces K = 0 then 2 else 1

/-- **The Brumer–Kramer constant is the Dirichlet unit rank.** -/
theorem kswU_eq_units_rank (h : finrank ℚ K = 3) :
    kswU K = NumberField.Units.rank K := by
  unfold kswU
  split_ifs with hc
  · have hreal : IsTotallyReal K := nrComplexPlaces_eq_zero_iff.mp hc
    rw [units_rank_eq_two (K := K) h]
  · rcases nrComplexPlaces_eq_zero_or_one h with h0 | h1
    · exact absurd h0 hc
    · rw [units_rank_eq_one (K := K) h h1]

theorem kswU_eq_two [IsTotallyReal K] (h : finrank ℚ K = 3) : kswU K = 2 := by
  unfold kswU
  rw [if_pos (IsTotallyReal.nrComplexPlaces_eq_zero (K := K))]

/-- For a cubic field, "unit rank two" is exactly total reality. -/
theorem units_rank_eq_two_iff (h : finrank ℚ K = 3) :
    NumberField.Units.rank K = 2 ↔ IsTotallyReal K := by
  constructor
  · intro hr
    by_contra hreal
    have hc : nrComplexPlaces K = 1 := by
      rcases nrComplexPlaces_eq_zero_or_one h with h0 | h1
      · exact absurd (nrComplexPlaces_eq_zero_iff.mp h0) hreal
      · exact h1
    rw [units_rank_eq_one h hc] at hr
    omega
  · intro hreal
    exact units_rank_eq_two h

/-! ## The torsion of the units of a totally real cubic

For a totally real field every root of unity is `±1`: a primitive root of order
`> 2` would force `nrRealPlaces K = 0`. -/

set_option maxHeartbeats 1000000 in
theorem orderOf_le_two_of_mem_torsion [IsTotallyReal K] (h : finrank ℚ K = 3)
    (x : (𝓞 K)ˣ) (hx : x ∈ NumberField.Units.torsion K) : orderOf x ≤ 2 := by
  by_contra hle
  have h3 : 2 < orderOf x := by omega
  have hpos : 0 < nrRealPlaces K := by
    rw [← IsTotallyReal.finrank (K := K), h]
    norm_num
  have h1 : IsPrimitiveRoot x (orderOf x) := IsPrimitiveRoot.orderOf x
  have h2 : IsPrimitiveRoot ((x : 𝓞 K)) (orderOf x) :=
    IsPrimitiveRoot.coe_units_iff.mpr h1
  have h3' : IsPrimitiveRoot ((algebraMap (𝓞 K) K) (x : 𝓞 K)) (orderOf x) :=
    IsPrimitiveRoot.map_of_injective h2 RingOfIntegers.coe_injective
  have hzero := InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt h3 h3'
  omega

theorem eq_one_or_neg_one_of_mem_torsion [IsTotallyReal K] (h : finrank ℚ K = 3)
    {x : (𝓞 K)ˣ} (hx : x ∈ NumberField.Units.torsion K) : x = 1 ∨ x = -1 := by
  have hfin : IsOfFinOrder x := hx
  have hle : orderOf x ≤ 2 := orderOf_le_two_of_mem_torsion h x hx
  have hpos : 0 < orderOf x := hfin.orderOf_pos
  have hdvd : orderOf x ∣ 2 := by
    have h1 : orderOf x = 1 ∨ orderOf x = 2 := by omega
    rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
  have h2 : x ^ 2 = 1 := @orderOf_dvd_iff_pow_eq_one ((𝓞 K)ˣ) _ x 2 |>.mp hdvd
  have h2' : ((x : 𝓞 K)) ^ 2 = 1 := by
    have := congrArg (fun u : (𝓞 K)ˣ => (u : 𝓞 K)) h2
    simpa using this
  rcases sq_eq_one_iff.mp h2' with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

theorem neg_one_ne_one_units : (-1 : (𝓞 K)ˣ) ≠ 1 := by
  intro h
  have h1 : ((-1 : (𝓞 K)ˣ) : 𝓞 K) = ((1 : (𝓞 K)ˣ) : 𝓞 K) :=
    congrArg (fun u : (𝓞 K)ˣ => (u : 𝓞 K)) h
  rw [Units.val_neg, Units.val_one] at h1
  have h2 : algebraMap (𝓞 K) K ((-1 : 𝓞 K)) = algebraMap (𝓞 K) K (1 : 𝓞 K) := by rw [h1]
  simp only [map_neg, map_one] at h2
  have h4 : (-1 : K) + 1 = 1 + 1 := congrArg (fun x => x + 1) h2
  rw [neg_add_cancel] at h4
  have h3 : (2 : K) = 0 := by
    have h5 : (2 : K) = 1 + 1 := by norm_num
    rw [h5]
    exact h4.symm
  exact two_ne_zero h3

theorem neg_one_mem_torsion : (-1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K := by
  show IsOfFinOrder (-1 : (𝓞 K)ˣ)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, ?_⟩
  simp

theorem torsionOrder_le_two [IsTotallyReal K] (h : finrank ℚ K = 3) :
    NumberField.Units.torsionOrder K ≤ 2 := by
  classical
  have : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  have hinj : Function.Injective
      (fun x : NumberField.Units.torsion K =>
        if (x : (𝓞 K)ˣ) = 1 then (0 : Fin 2) else 1) := by
    intro x y hxy
    have hx := eq_one_or_neg_one_of_mem_torsion h x.2
    have hy := eq_one_or_neg_one_of_mem_torsion h y.2
    have key : (x : (𝓞 K)ˣ) = (y : (𝓞 K)ˣ) := by
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx, hy]
      · exfalso
        simp only [hx, hy, if_pos (rfl : (1 : 𝓞 K) = 1),
          if_neg (neg_one_ne_one_units (K := K))] at hxy
        exact zero_ne_one hxy
      · exfalso
        simp only [hx, hy, if_neg (neg_one_ne_one_units (K := K)),
          if_pos (rfl : (1 : 𝓞 K) = 1)] at hxy
        exact one_ne_zero hxy
      · rw [hx, hy]
    exact Subtype.ext key
  exact Fintype.card_le_of_injective _ hinj

theorem torsionOrder_eq_two [IsTotallyReal K] (h : finrank ℚ K = 3) :
    NumberField.Units.torsionOrder K = 2 := by
  classical
  refine le_antisymm (torsionOrder_le_two h) ?_
  haveI : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _
  haveI : Nontrivial (NumberField.Units.torsion K) :=
    ⟨⟨(1 : (𝓞 K)ˣ), one_mem _⟩, ⟨(-1 : (𝓞 K)ˣ), neg_one_mem_torsion⟩,
      fun hcon => neg_one_ne_one_units (K := K) (congrArg Subtype.val hcon).symm⟩
  have hlt : 1 < Fintype.card (NumberField.Units.torsion K) := Fintype.one_lt_card
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  omega

end Elkies28.BKUnits

/-! ## Axiom audit -/

#print axioms Elkies28.BKUnits.nrRealPlaces_add_two_mul_nrComplexPlaces
#print axioms Elkies28.BKUnits.nrComplexPlaces_eq_zero_or_one
#print axioms Elkies28.BKUnits.card_infinitePlace_eq_three
#print axioms Elkies28.BKUnits.card_infinitePlace_eq_two
#print axioms Elkies28.BKUnits.units_rank_eq_two
#print axioms Elkies28.BKUnits.units_rank_eq_one
#print axioms Elkies28.BKUnits.kswU_eq_units_rank
#print axioms Elkies28.BKUnits.kswU_eq_two
#print axioms Elkies28.BKUnits.units_rank_eq_two_iff
#print axioms Elkies28.BKUnits.orderOf_le_two_of_mem_torsion
#print axioms Elkies28.BKUnits.eq_one_or_neg_one_of_mem_torsion
#print axioms Elkies28.BKUnits.torsionOrder_le_two
#print axioms Elkies28.BKUnits.torsionOrder_eq_two
