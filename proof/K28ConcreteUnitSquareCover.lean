import K28RealUnitSquareCover

/-!
# Concrete supplied-pair unit square covers

This module compares the eight binary products of a supplied signed unit pair
with the eight products in the proved Dirichlet fundamental-system cover.
The comparison is entirely in field square classes.  No supplied unit is
asserted to be fundamental, and no regulator or unit-index statement is used.

The unsigned non-square conditions on a pair do not by themselves exclude the
class of `-1` from their span.  Consequently the independence hypothesis below
is explicitly about all seven nonzero signed binary products.  A separate
constructor isolates the three signed/unsigned cross conditions needed in
addition to unsigned independence and nonsquareness of `-1`.
-/

open NumberField
open scoped BigOperators

namespace Elkies28.K28ConcreteUnitSquareCover

noncomputable section

open Elkies28.K28ClassTwoTorsionBridge
open Elkies28.K28ClassTwoTorsionCharacters
open Elkies28.K28UnitSquareCover
open Elkies28.K28RealUnitSquareCover

/-- The actual K28 field has no square root of `-1`, as seen under any one of
its real embeddings. -/
theorem K28_neg_one_not_isSquare : ¬ IsSquare (-1 : K28Cubic.K) := by
  obtain ⟨r₁, r₂, r₃, h₁₂, h₂₃, h₁, h₂, h₃⟩ := K28Cubic.hR_three_roots
  let φ := K28TotallyReal.realEmb r₁ h₁
  rintro ⟨z, hz⟩
  have hmap := congrArg φ hz
  simp only [map_neg, map_one, map_mul] at hmap
  nlinarith [sq_nonneg (φ z)]

/-- Unit-level formulation of `K28_neg_one_not_isSquare`. -/
theorem K28_neg_one_not_unit_square :
    ¬ ∃ z : K28Cubic.Kˣ, (-1 : K28Cubic.Kˣ) = z ^ 2 := by
  rintro ⟨z, hz⟩
  apply K28_neg_one_not_isSquare
  refine ⟨(z : K28Cubic.K), ?_⟩
  simpa [pow_two] using congrArg Units.val hz

private lemma zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  decide +revert

private lemma zmodTwo_add_eq_zero_iff {a b : ZMod 2} : a + b = 0 ↔ a = b := by
  rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;> decide

/-- The nonzero binary products of a supplied family are independent modulo
field squares.  The statement uses only genuine algebraic units, field units,
and the already-defined integral binary representative products. -/
def binaryFieldSquareIndependent
    {R : Type*} [CommRing R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] [IsDedekindDomain R]
    {ι : Type*} [Fintype ι] (x : ι → Rˣ) : Prop :=
  ∀ c : ι → ZMod 2, c ≠ 0 →
    ¬ ∃ z : Kˣ, fieldUnitOfAlgebraUnit (R := R) (K := K)
      (unitRepresentativeProduct x (binaryExponent c)) = z ^ 2

private lemma binaryExponent_add_eq_aux (a b : ZMod 2) :
    (if a = 0 then (0 : ℤ) else 1) + (if b = 0 then (0 : ℤ) else 1) =
      (if a + b = 0 then (0 : ℤ) else 1) +
        2 * (if a = 0 then 0 else if b = 0 then 0 else 1) := by
  rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;> decide

/-- Addition of binary exponents, with the even correction kept explicit. -/
lemma binaryExponent_add_eq {ι : Type*} (c d : ι → ZMod 2) (i : ι) :
    binaryExponent c i + binaryExponent d i =
      binaryExponent (c + d) i +
        2 * (if c i = 0 then 0 else binaryExponent d i) := by
  exact binaryExponent_add_eq_aux (c i) (d i)

/-- Multiplying two binary representative products changes their coefficient
vectors by addition in `ZMod 2`, up to an explicit integral-unit square. -/
lemma unitRepresentativeProduct_binaryExponent_add
    {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (x : ι → Rˣ) (c d : ι → ZMod 2) :
    unitRepresentativeProduct x (binaryExponent c) *
        unitRepresentativeProduct x (binaryExponent d) =
      unitRepresentativeProduct x (binaryExponent (c + d)) *
        (unitRepresentativeProduct x
          (fun i => if c i = 0 then 0 else binaryExponent d i)) ^ 2 := by
  classical
  simp only [unitRepresentativeProduct, ← Finset.prod_mul_distrib, ← zpow_add, pow_two]
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  rw [binaryExponent_add_eq c d i]
  ring

/-- Signed binary square-class independence transfers the proved eight-class
Dirichlet cover to any supplied pair.  The proof uses a finite self-map on
binary coefficient vectors, not a fundamentality or regulator assumption. -/
theorem binaryUnitSquareCover_signedUnitFamily_of_binaryFieldSquareIndependent
    (u : Fin 2 → (𝓞 K28Cubic.K)ˣ)
    (hindep : binaryFieldSquareIndependent (R := 𝓞 K28Cubic.K)
      (K := K28Cubic.K) (signedUnitFamily u)) :
    binaryUnitSquareCover (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
      (signedUnitFamily u) := by
  classical
  let A : (Fin 3 → ZMod 2) → (𝓞 K28Cubic.K)ˣ := fun c =>
    unitRepresentativeProduct
      (rankTwoSignedFundSystem K28Cubic.K K28_units_rank_eq_two) (binaryExponent c)
  let B : (Fin 3 → ZMod 2) → (𝓞 K28Cubic.K)ˣ := fun c =>
    unitRepresentativeProduct (signedUnitFamily u) (binaryExponent c)
  have hcover := binaryUnitSquareCover_K28_rankTwoFundSystem
  choose next z hnext using fun c : Fin 3 → ZMod 2 => hcover (B c)
  have hnext_inj : Function.Injective next := by
    intro c d hcd
    by_contra hne
    have hsum : c + d ≠ 0 := by
      intro hzero
      apply hne
      funext i
      apply zmodTwo_add_eq_zero_iff.mp
      exact congrFun hzero i
    apply hindep (c + d) hsum
    have hc : fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (B c) =
        z c ^ 2 * (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
          (A (next c)))⁻¹ := by
      calc
        _ = (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (B c) *
            fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
              (A (next c))) *
            (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
              (A (next c)))⁻¹ := by group
        _ = _ := by rw [hnext c]
    have hd : fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (B d) =
        z d ^ 2 * (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
          (A (next c)))⁻¹ := by
      have hd' := hnext d
      rw [← hcd] at hd'
      calc
        _ = (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (B d) *
            fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
              (A (next c))) *
            (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
              (A (next c)))⁻¹ := by group
        _ = _ := by rw [hd']
    let q : (𝓞 K28Cubic.K)ˣ := unitRepresentativeProduct (signedUnitFamily u)
      (fun i => if c i = 0 then 0 else binaryExponent d i)
    have hprod : B c * B d = B (c + d) * q ^ 2 := by
      exact unitRepresentativeProduct_binaryExponent_add (signedUnitFamily u) c d
    have hsqprod :
        fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (B c * B d) =
          (z c * z d * (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K)
            (K := K28Cubic.K) (A (next c)))⁻¹) ^ 2 := by
      rw [map_mul, hc, hd]
      simp only [pow_two]
      ac_rfl
    refine ⟨z c * z d * (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K)
      (K := K28Cubic.K) (A (next c)))⁻¹ *
        (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) q)⁻¹, ?_⟩
    change fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
      (B (c + d)) = _
    calc
      fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (B (c + d)) =
          fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (B c * B d) *
            (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
              (q ^ 2))⁻¹ := by
        rw [hprod, map_mul, map_pow]
        simp only [pow_two]
        group
      _ = _ := by
        rw [hsqprod, map_pow, ← inv_pow]
        simp only [pow_two]
        ac_rfl
  have hnext_surj : Function.Surjective next := Finite.surjective_of_injective hnext_inj
  intro v
  obtain ⟨a, y, hy⟩ := hcover v
  obtain ⟨c, rfl⟩ := hnext_surj a
  refine ⟨c, y * z c * (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K)
    (K := K28Cubic.K) (A (next c)))⁻¹, ?_⟩
  change fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) v *
    fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (B c) = _
  have hv : fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) v =
      y ^ 2 * (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
        (A (next c)))⁻¹ := by
    calc
      _ = (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) v *
          fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
            (A (next c))) *
          (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
            (A (next c)))⁻¹ := by group
      _ = _ := by rw [hy]
  have hc : fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (B c) =
      z c ^ 2 * (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
        (A (next c)))⁻¹ := by
    calc
      _ = (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (B c) *
          fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
            (A (next c))) *
          (fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
            (A (next c)))⁻¹ := by group
      _ = _ := by rw [hnext c]
  rw [hv, hc]
  simp only [pow_two]
  ac_rfl

/-- The same signed independence proves the free two-saturation condition used
by the existing connector.  The square root supplied by the cover is proved
integral by `exists_algebraUnit_eq_of_fieldUnit_sq`. -/
theorem freeUnitSquareClassSpan_of_binaryFieldSquareIndependent
    (u : Fin 2 → (𝓞 K28Cubic.K)ˣ)
    (hindep : binaryFieldSquareIndependent (R := 𝓞 K28Cubic.K)
      (K := K28Cubic.K) (signedUnitFamily u)) :
    freeUnitSquareClassSpan u := by
  classical
  intro f
  let v : (𝓞 K28Cubic.K)ˣ := unitRepresentativeProduct
    (rankTwoFundSystem K28Cubic.K K28_units_rank_eq_two) f
  obtain ⟨c, z, hz⟩ :=
    (binaryUnitSquareCover_signedUnitFamily_of_binaryFieldSquareIndependent u hindep) v
  let c₀ : ZMod 2 := c 0
  let e : Fin 2 → ZMod 2 := ![c 1, c 2]
  have hc : c = rankTwoCoefficients c₀ (e 0) (e 1) := by
    funext i
    fin_cases i <;> rfl
  have hsquare : fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
      (v * unitRepresentativeProduct (signedUnitFamily u) (binaryExponent c)) = z ^ 2 := by
    rw [map_mul]
    exact hz
  obtain ⟨w, hw⟩ := exists_algebraUnit_eq_of_fieldUnit_sq hsquare
  have hmap : fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
      (v * unitRepresentativeProduct (signedUnitFamily u) (binaryExponent c)) =
        fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (w ^ 2) := by
    rw [map_pow, hw]
    exact hsquare
  have hvw : v * unitRepresentativeProduct (signedUnitFamily u) (binaryExponent c) =
      w ^ 2 := by
    apply Units.ext
    apply IsFractionRing.injective (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
    exact congrArg Units.val hmap
  rw [hc, unitRepresentativeProduct_signedUnitFamily] at hvw
  have hneg : (-1 : (𝓞 K28Cubic.K)ˣ) ∈ Units.torsion K28Cubic.K := by
    show IsOfFinOrder (-1 : (𝓞 K28Cubic.K)ˣ)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by simp⟩
  by_cases hzero : c₀ = 0
  · refine ⟨e, 1, (Units.torsion K28Cubic.K).one_mem, w, ?_⟩
    simpa [c₀, hzero, binaryExponent] using hvw
  · have hone : c₀ = 1 := (zmodTwo_eq_zero_or_one c₀).resolve_left hzero
    refine ⟨e, -1, hneg, w, ?_⟩
    have hn := congrArg Neg.neg hvw
    simpa [c₀, hone, binaryExponent] using hn

/-- Unsigned pair independence, nonsquareness of `-1`, and the three cross
conditions together give independence of all seven nonzero signed products.
The cross conditions are necessary: unsigned independence alone does not keep
`-1` out of the pair's field square-class span. -/
theorem binaryFieldSquareIndependent_signedUnitFamily_of_pair_and_cross
    (u : Fin 2 → (𝓞 K28Cubic.K)ˣ)
    (hpair : binaryFieldSquareIndependent (R := 𝓞 K28Cubic.K)
      (K := K28Cubic.K) u)
    (hminus1 : ¬ ∃ z : K28Cubic.Kˣ, (-1 : K28Cubic.Kˣ) = z ^ 2)
    (hcross : ∀ e : Fin 2 → ZMod 2, e ≠ 0 →
      ¬ ∃ z : K28Cubic.Kˣ, (-1 : K28Cubic.Kˣ) *
        fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
          (unitRepresentativeProduct u (binaryExponent e)) = z ^ 2) :
    binaryFieldSquareIndependent (R := 𝓞 K28Cubic.K)
      (K := K28Cubic.K) (signedUnitFamily u) := by
  classical
  intro c hc
  let c₀ : ZMod 2 := c 0
  let e : Fin 2 → ZMod 2 := ![c 1, c 2]
  have hceq : c = rankTwoCoefficients c₀ (e 0) (e 1) := by
    funext i
    fin_cases i <;> rfl
  have hsign : fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
      (-1) = -1 := by
    apply Units.ext
    simp
  by_cases hzero : c₀ = 0
  · by_cases he : e = 0
    · exfalso
      apply hc
      rw [hceq]
      funext i
      fin_cases i <;> simp [c₀, e, hzero, he, rankTwoCoefficients]
    · rw [hceq, unitRepresentativeProduct_signedUnitFamily, map_mul, map_zpow]
      simpa [hzero, binaryExponent] using hpair e he
  · have hone : c₀ = 1 := (zmodTwo_eq_zero_or_one c₀).resolve_left hzero
    by_cases he : e = 0
    · rw [hceq, unitRepresentativeProduct_signedUnitFamily, map_mul, map_zpow]
      simpa [hone, he, binaryExponent, unitRepresentativeProduct, hsign] using hminus1
    · rw [hceq, unitRepresentativeProduct_signedUnitFamily, map_mul, map_zpow]
      simpa [hone, binaryExponent, hsign] using hcross e he

/-- Concrete conditional cover with unsigned and signed/unsigned cross
non-square hypotheses.  The actual K28 real embedding supplies nonsquareness
of `-1`; no concrete pair or fundamentality is assumed. -/
theorem binaryUnitSquareCover_signedUnitFamily_of_pair_and_cross
    (u : Fin 2 → (𝓞 K28Cubic.K)ˣ)
    (hpair : binaryFieldSquareIndependent (R := 𝓞 K28Cubic.K)
      (K := K28Cubic.K) u)
    (hcross : ∀ e : Fin 2 → ZMod 2, e ≠ 0 →
      ¬ ∃ z : K28Cubic.Kˣ, (-1 : K28Cubic.Kˣ) *
        fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
          (unitRepresentativeProduct u (binaryExponent e)) = z ^ 2) :
    binaryUnitSquareCover (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
      (signedUnitFamily u) :=
  binaryUnitSquareCover_signedUnitFamily_of_binaryFieldSquareIndependent u
    (binaryFieldSquareIndependent_signedUnitFamily_of_pair_and_cross u hpair
      K28_neg_one_not_unit_square hcross)

/-- Free two-saturation modulo torsion under the same explicit unsigned and
cross non-square hypotheses. -/
theorem freeUnitSquareClassSpan_of_pair_and_cross
    (u : Fin 2 → (𝓞 K28Cubic.K)ˣ)
    (hpair : binaryFieldSquareIndependent (R := 𝓞 K28Cubic.K)
      (K := K28Cubic.K) u)
    (hcross : ∀ e : Fin 2 → ZMod 2, e ≠ 0 →
      ¬ ∃ z : K28Cubic.Kˣ, (-1 : K28Cubic.Kˣ) *
        fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
          (unitRepresentativeProduct u (binaryExponent e)) = z ^ 2) :
    freeUnitSquareClassSpan u :=
  freeUnitSquareClassSpan_of_binaryFieldSquareIndependent u
    (binaryFieldSquareIndependent_signedUnitFamily_of_pair_and_cross u hpair
      K28_neg_one_not_unit_square hcross)

end
end Elkies28.K28ConcreteUnitSquareCover

#print sig Elkies28.K28ConcreteUnitSquareCover.K28_neg_one_not_isSquare
#print sig Elkies28.K28ConcreteUnitSquareCover.K28_neg_one_not_unit_square
#print sig Elkies28.K28ConcreteUnitSquareCover.binaryFieldSquareIndependent
#print sig Elkies28.K28ConcreteUnitSquareCover.binaryExponent_add_eq
#print sig Elkies28.K28ConcreteUnitSquareCover.unitRepresentativeProduct_binaryExponent_add
#print sig Elkies28.K28ConcreteUnitSquareCover.binaryUnitSquareCover_signedUnitFamily_of_binaryFieldSquareIndependent
#print sig Elkies28.K28ConcreteUnitSquareCover.freeUnitSquareClassSpan_of_binaryFieldSquareIndependent
#print sig Elkies28.K28ConcreteUnitSquareCover.binaryFieldSquareIndependent_signedUnitFamily_of_pair_and_cross
#print sig Elkies28.K28ConcreteUnitSquareCover.binaryUnitSquareCover_signedUnitFamily_of_pair_and_cross
#print sig Elkies28.K28ConcreteUnitSquareCover.freeUnitSquareClassSpan_of_pair_and_cross

#print axioms Elkies28.K28ConcreteUnitSquareCover.K28_neg_one_not_isSquare
#print axioms Elkies28.K28ConcreteUnitSquareCover.K28_neg_one_not_unit_square
#print axioms Elkies28.K28ConcreteUnitSquareCover.binaryFieldSquareIndependent
#print axioms Elkies28.K28ConcreteUnitSquareCover.binaryExponent_add_eq
#print axioms Elkies28.K28ConcreteUnitSquareCover.unitRepresentativeProduct_binaryExponent_add
#print axioms Elkies28.K28ConcreteUnitSquareCover.binaryUnitSquareCover_signedUnitFamily_of_binaryFieldSquareIndependent
#print axioms Elkies28.K28ConcreteUnitSquareCover.freeUnitSquareClassSpan_of_binaryFieldSquareIndependent
#print axioms Elkies28.K28ConcreteUnitSquareCover.binaryFieldSquareIndependent_signedUnitFamily_of_pair_and_cross
#print axioms Elkies28.K28ConcreteUnitSquareCover.binaryUnitSquareCover_signedUnitFamily_of_pair_and_cross
#print axioms Elkies28.K28ConcreteUnitSquareCover.freeUnitSquareClassSpan_of_pair_and_cross

-- Audited declarations from the existing cover and integral-square-root API.
#print sig Elkies28.K28RealUnitSquareCover.K28_units_rank_eq_two
#print sig Elkies28.K28RealUnitSquareCover.binaryUnitSquareCover_K28_rankTwoFundSystem
#print sig Elkies28.K28RealUnitSquareCover.unitRepresentativeProduct_signedUnitFamily
#print sig Elkies28.K28ClassTwoTorsionCharacters.exists_algebraUnit_eq_of_fieldUnit_sq
#print sig Elkies28.K28RealUnitSquareCover.binaryUnitSquareCover_signedUnitFamily_of_freeUnitSquareClassSpan

#print sig K28Cubic.hR_three_roots
#print axioms K28Cubic.hR_three_roots
#print axioms Elkies28.K28RealUnitSquareCover.K28_units_rank_eq_two
#print axioms Elkies28.K28RealUnitSquareCover.binaryUnitSquareCover_K28_rankTwoFundSystem
#print axioms Elkies28.K28RealUnitSquareCover.unitRepresentativeProduct_signedUnitFamily
#print axioms Elkies28.K28ClassTwoTorsionCharacters.exists_algebraUnit_eq_of_fieldUnit_sq
#print axioms Elkies28.K28RealUnitSquareCover.binaryUnitSquareCover_signedUnitFamily_of_freeUnitSquareClassSpan
