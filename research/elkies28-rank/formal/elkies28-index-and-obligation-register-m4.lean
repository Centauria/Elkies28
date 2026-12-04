/-
# Elkies 28: integration index and obligation register (direction D)

Swarm `smx33yab0`, member `m4`, direction (D) "integrator/checker".

This module is an **index**, not a proof of the open target.  It

* pins the curve data and its discriminant in one place (`curve`, `curve_Δ`),
* records the numerical constants that the four member directions rely on
  (direction A: parity / second descent, B: class count and unit index,
  C: the finite `F_2` half-saturation certificate),
* gives a single named place (`Bounds`, `ParityData`) where every unproved
  arithmetic-geometry input must be supplied, and
* states the wiring theorem that turns those inputs into the target.

Nothing here assumes `Module.finrank ℤ (Affine.Point curve) = 28`; the field `upper`
of `Bounds` *is* the open upper bound and is stated openly as a hypothesis.
No `sorry`, no `axiom`, no `native_decide`, no `opaque`: the axiom audit at
the end of the file prints only `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib

namespace Elkies28M4

open WeierstrassCurve WeierstrassCurve.Affine

/-! ## 1. The curve -/

/-- The integer `a₄` of Elkies' rank-28 curve. -/
def c4 : ℤ := -20067762415575526585033208209338542750930230312178956502

/-- The integer `a₆` of Elkies' rank-28 curve. -/
def c6 : ℤ := 34481611795030556467032985690390720374855944359319180361266008296291939448732243429

/-- Elkies' rank-28 curve over `ℚ`, with the coefficients of the pinned target
(`FormalConjectures/Wikipedia/EllipticCurveRank.lean`, commit `9097e2f`). -/
def curve : Affine ℚ where
  a₁ := 1
  a₂ := -1
  a₃ := 1
  a₄ := (c4 : ℚ)
  a₆ := (c6 : ℚ)

theorem curve_a₁ : curve.a₁ = 1 := rfl
theorem curve_a₂ : curve.a₂ = -1 := rfl
theorem curve_a₃ : curve.a₃ = 1 := rfl
theorem curve_a₄ : curve.a₄ = (c4 : ℚ) := rfl
theorem curve_a₆ : curve.a₆ = (c6 : ℚ) := rfl

/-! ## 2. Discriminant and goodness -/

/-- `b₂ = a₁² + 4a₂ = -3` and `b₆ = a₃² + 4a₆ = 1 + 4a₆`. -/
theorem curve_b₂_b₆ : curve.b₂ = -3 ∧ curve.b₆ = 1 + 4 * (c6 : ℚ) := by
  constructor <;> (simp only [curve, b₂, b₆]; norm_num [c4, c6])

/-- The discriminant, in the factored form recorded by the pinned target.  The
kernel checks the whole 138-digit integer identity (`norm_num`). -/
theorem curve_Δ : curve.Δ =
    2 ^ 15 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3 *
    48463 * 20650099 * 315574902691581877528345013999136728634663121 *
    376018840263193489397987439236873583997122096511452343225772113000611087671413 := by
  rw [curve, Δ, b₂, b₄, b₆, b₈]; norm_num [c4, c6]

/-- The bad primes of the curve are exactly `2, 3, 5, 7, 11, 13, 17, 19` and the
four large primes in `curve_Δ`; in particular `23` and `29` are good. -/
theorem curve_Δ_ne_zero : curve.Δ ≠ 0 := by
  rw [curve_Δ]; norm_num

instance curveIsElliptic : curve.IsElliptic where
  isUnit := by rw [curve_Δ]; norm_num

/-! ## 3. Numerical constants used by the reductions -/

/-- The class-count threshold `2^21` (direction B: `h < 2^22 ⇒ g ≤ 21`). -/
theorem two_pow_21 : 2 ^ 21 = 2097152 := by norm_num

/-- The class-count threshold `2^22` (direction B: `h < 4·2^20 = 2^22`). -/
theorem two_pow_22 : 2 ^ 22 = 4194304 := by norm_num

/-- The two ways of writing the same threshold; the prior notes state the class
number bound as `h < 4·2^20 = 2^22`, so this is the constant that must agree. -/
theorem four_mul_two_pow_20 : 4 * 2 ^ 20 = 2 ^ 22 := by norm_num

theorem two_pow_21_lt_two_pow_22 : 2 ^ 21 < 2 ^ 22 := by norm_num

/-! ## 4. The 2-division cubic

The rational roots of `4x³ + b₂x² + 2b₄x + b₆` are the `x`-coordinates of the
rational 2-torsion points.  Its reduction modulo the good prime `23` has no
root at all, which is the finite check behind `E[2](ℚ) = 0`. -/

/-- The 2-division cubic of a Weierstrass curve. -/
def div2 (W : WeierstrassCurve ℚ) (x : ℚ) : ℚ :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

/-- Expanded form of `div2 curve`, matching the shape used for the `decide`
check below and in `research/elkies28-rank/checks/GroupRankBridge.lean`. -/
theorem div2_curve_eq (x : ℚ) :
    div2 curve x = 4 * x ^ 3 + (-3) * x ^ 2 +
      (2 * (2 * (c4 : ℚ) + 1)) * x + (1 + 4 * (c6 : ℚ)) := by
  simp only [div2, curve, b₂, b₄, b₆, c4, c6]
  ring

/-- `div2 curve` has no root modulo the good prime `23`: kernel-checked
enumeration over all 23 residues (no `native_decide`). -/
theorem div2_no_root_mod_23 : ∀ x : ZMod 23,
    4 * x ^ 3 + (-3) * x ^ 2 +
      (2 * (2 * (-20067762415575526585033208209338542750930230312178956502 : ℤ) + 1)) * x +
      (1 + 4 * 34481611795030556467032985690390720374855944359319180361266008296291939448732243429 : ℤ)
      ≠ 0 := by
  decide


/-! ## 5. No rational 2-torsion: `E[2](ℚ) = 0`

This closes one of the inputs that the parity/descent and half-saturation
directions list as hypotheses.  Two ingredients:

* the 2-division cubic `4x³ + b₂x² + 2b₄x + b₆` has no rational root, proved
  from the integral root theorem (`exists_integer_of_is_root_of_monic`) together
  with the kernel check `div2_no_root_mod_23` at the good prime `23`;
* a point `P ≠ 0` with `P + P = 0` is of the form `.some x y` with
  `y = negY x y`, and substituting into the curve equation makes `x` a rational
  root of the 2-division cubic.

Everything is unconditional: the only axioms are the three standard ones. -/

/-- The monic model `u ↦ u³ - 3u² + (16a₄ + 8)u + (64a₆ + 16)` of the
2-division cubic, in the variable `u = 4x`. -/
def cubM (u : ℚ) : ℚ := u ^ 3 - 3 * u ^ 2 + (16 * (c4 : ℚ) + 8) * u + (64 * (c6 : ℚ) + 16)

/-- Integer-valued version of `cubM`, used for the reduction modulo `23`. -/
def cubMi (u : ℤ) : ℤ := u ^ 3 - 3 * u ^ 2 + (16 * c4 + 8) * u + (64 * c6 + 16)

/-- `cubM (4x) = 16 · (2-division cubic at x)`. -/
theorem cubM_mul_four (x : ℚ) : cubM (4 * x) = 16 * div2 curve x := by
  simp only [cubM, div2, curve, b₂, b₄, b₆, c4, c6]
  ring

theorem cubMi_cast (u : ℤ) : ((cubMi u : ℤ) : ℚ) = cubM (u : ℚ) := by
  simp only [cubMi, cubM]
  push_cast
  ring

/-- `cubM` has no root modulo the good prime `23`; kernel-checked enumeration
over the 23 residues, no `native_decide`. -/
theorem cubMi_no_root_mod_23 : ∀ v : ZMod 23,
    v ^ 3 - 3 * v ^ 2 + (((16 * c4 + 8 : ℤ) : ZMod 23)) * v +
      (((64 * c6 + 16 : ℤ) : ZMod 23)) ≠ 0 := by
  decide

/-- Any rational root of the monic cubic `cubM` is an integer (integral root
theorem, `Mathlib/RingTheory/Polynomial/RationalRoot.lean`). -/
theorem cubM_int {u : ℚ} (h : cubM u = 0) : ∃ m : ℤ, (m : ℚ) = u := by
  have hmonic : (Polynomial.X ^ 3 - Polynomial.C (3 : ℤ) * Polynomial.X ^ 2
      + Polynomial.C (16 * c4 + 8) * Polynomial.X + Polynomial.C (64 * c6 + 16)).Monic := by
    have hh : Polynomial.X ^ 3 - Polynomial.C (3 : ℤ) * Polynomial.X ^ 2
        + Polynomial.C (16 * c4 + 8) * Polynomial.X + Polynomial.C (64 * c6 + 16)
        = Polynomial.X ^ 3 + (-(Polynomial.C (3 : ℤ) * Polynomial.X ^ 2)
            + Polynomial.C (16 * c4 + 8) * Polynomial.X + Polynomial.C (64 * c6 + 16)) := by ring
    rw [hh]
    refine Polynomial.monic_X_pow_add ?_
    compute_degree!
  have haeval : Polynomial.aeval u (Polynomial.X ^ 3 - Polynomial.C (3 : ℤ) * Polynomial.X ^ 2
      + Polynomial.C (16 * c4 + 8) * Polynomial.X + Polynomial.C (64 * c6 + 16)) = 0 := by
    have h' : Polynomial.eval₂ (Int.castRingHom ℚ) u
        (Polynomial.X ^ 3 - Polynomial.C (3 : ℤ) * Polynomial.X ^ 2
          + Polynomial.C (16 * c4 + 8) * Polynomial.X + Polynomial.C (64 * c6 + 16)) = 0 := by
      rw [show Polynomial.eval₂ (Int.castRingHom ℚ) u
            (Polynomial.X ^ 3 - Polynomial.C (3 : ℤ) * Polynomial.X ^ 2
              + Polynomial.C (16 * c4 + 8) * Polynomial.X + Polynomial.C (64 * c6 + 16)) = cubM u from by
        simp only [cubM, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
          Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
        norm_num]
      exact h
    exact h'
  obtain ⟨m, hm, -⟩ := exists_integer_of_is_root_of_monic hmonic haeval
  exact ⟨m, hm.symm⟩

/-- The monic cubic `cubM` has no rational root. -/
theorem cubM_no_root : ∀ u : ℚ, cubM u ≠ 0 := by
  intro u hu
  obtain ⟨m, hm⟩ := cubM_int hu
  have h1 : cubM (m : ℚ) = 0 := by rw [hm]; exact hu
  have h2 : cubMi m = 0 := by
    have h2' : ((cubMi m : ℤ) : ℚ) = 0 := by rw [cubMi_cast]; exact h1
    exact_mod_cast h2'
  have h3 : ((cubMi m : ℤ) : ZMod 23) = 0 := by rw [h2]; norm_num
  have h4 : (m : ZMod 23) ^ 3 - 3 * (m : ZMod 23) ^ 2
      + (((16 * c4 + 8 : ℤ) : ZMod 23)) * (m : ZMod 23)
      + (((64 * c6 + 16 : ℤ) : ZMod 23)) = 0 := by
    rw [← h3]
    simp only [cubMi]
    push_cast
    ring
  exact cubMi_no_root_mod_23 (m : ZMod 23) h4

/-- **The 2-division cubic of the Elkies curve has no rational root.**  The
rational roots of this cubic are exactly the `x`-coordinates of the rational
2-torsion points. -/
theorem div2_no_rat_root : ∀ x : ℚ, div2 curve x ≠ 0 := by
  intro x hx
  have h : cubM (4 * x) = 0 := by rw [cubM_mul_four, hx]; ring
  exact cubM_no_root (4 * x) h

/-- A point of order dividing `2` is either `0`, or has `y = negY x y`, and then
its `x`-coordinate is a root of the 2-division cubic. -/
theorem div2_eq_zero_of_negY {x y : ℚ} (hy : y = curve.negY x y) (heq : curve.Equation x y) :
    div2 curve x = 0 := by
  have h1 : y ^ 2 + x * y + y = x ^ 3 + -x ^ 2 + (c4 : ℚ) * x + (c6 : ℚ) := by
    have h1' := (equation_iff (W := curve) x y).mp heq
    simpa [curve] using h1'
  have h2 : 2 * y = -x - 1 := by
    have h2' := hy
    simp only [WeierstrassCurve.Affine.negY, curve] at h2'
    linarith
  rw [div2_curve_eq]
  nlinarith [h1, h2]

/-- **`E[2](ℚ) = 0`**: the Elkies curve has no nonzero rational point of order
`2`.  This is the `NoTwoTorsion` input used by the parity/second-descent and the
half-saturation directions, proved here unconditionally. -/
theorem two_torsion_eq_zero : ∀ P : Affine.Point curve, (2 : ℕ) • P = 0 → P = 0 := by
  rintro (_ | ⟨x, y, hns⟩) hP
  · rfl
  · have h2 : Affine.Point.some x y hns + Affine.Point.some x y hns = 0 := by
      rw [show Affine.Point.some x y hns + Affine.Point.some x y hns
          = (2 : ℕ) • Affine.Point.some x y hns from (two_nsmul _).symm]
      exact hP
    have hy : y = curve.negY x y := by
      by_contra hy
      rw [Affine.Point.add_self_of_Y_ne hy] at h2
      exact Affine.Point.some_ne_zero _ h2
    exact absurd (div2_eq_zero_of_negY hy hns.1) (div2_no_rat_root x)

/-- Additive form of `two_torsion_eq_zero`, matching the `NoTwoTorsion`
hypothesis used in the half-saturation reduction. -/
theorem two_torsion_eq_zero_add : ∀ P : Affine.Point curve, P + P = 0 → P = 0 := by
  intro P hP
  refine two_torsion_eq_zero P ?_
  rw [two_nsmul]
  exact hP

/-- The predicate that the half-saturation reduction (direction C, draft
`.ultramath/smx33yab0/m3/draft/HalfSaturation.lean`, `Elkies28HalfSat.NoTwoTorsion`)
takes as an input, in the same shape. -/
def NoTwoTorsion (A : Type*) [AddCommGroup A] : Prop := ∀ a : A, a + a = 0 → a = 0

/-- **The integration point**: the Elkies curve satisfies the `NoTwoTorsion`
hypothesis that the half-saturation reduction needs, unconditionally. -/
theorem curve_noTwoTorsion : NoTwoTorsion (Affine.Point curve) :=
  two_torsion_eq_zero_add

/-! ## 6. Obligation register

`Bounds` is the only place where the target is touched, and it does not assume
it: it splits it into the two halves that the surrounding work supplies.  The
lower half is a proved theorem of the prior audited artifact
`research/elkies28-rank/checks/LowerBoundLocal.lean`; the upper half is the open
obligation.  `ParityData` records the shape of the parity/second-descent input
(direction A) without claiming it. -/

/-- The two halves of `Module.finrank ℤ (Affine.Point curve) = 28`.
`lower` was established in the earlier audited run; `upper` is open. -/
structure Bounds where
  lower : 28 ≤ Module.finrank ℤ (Affine.Point curve)
  upper : Module.finrank ℤ (Affine.Point curve) ≤ 28

/-- Glue lemma: the target is exactly the conjunction of the two bounds.  This
is a reduction of the target to `Bounds.upper`, not a proof of the target. -/
theorem rank_eq_28_of_bounds (B : Bounds) : Module.finrank ℤ (Affine.Point curve) = 28 :=
  le_antisymm B.upper B.lower

/-- The data of the parity/second-descent reduction, with every unproved input as
a named field.  `r` is the rank, `v = dim Sel₂`, `w = dim im(Sel₄ → Sel₂)`,
`c = v - w` and `g = dim_{F₂} Cl(K28)[2]`. -/
structure ParityData where
  r : ℕ
  v : ℕ
  w : ℕ
  g : ℕ
  c : ℕ
  /-- the lower bound `28 ≤ r` (established, `LowerBoundLocal.lean`) -/
  r_lower : 28 ≤ r
  /-- `r ≤ w` (descent comparison; arithmetic-geometry input) -/
  r_le_w : r ≤ w
  /-- `v = w + c` (definition of `c`) -/
  v_eq : v = w + c
  /-- `v ≤ g + 8` (Brumer–Kramer / `2`-Selmer dimension bound) -/
  v_le : v ≤ g + 8
  /-- root number `+1` forces `v` even -/
  v_even : Even v
  /-- `c` is even (Cassels–Tate pairing input) -/
  c_even : Even c
  /-- the pairing/codimension output: `r ≤ 2⌊(g+8)/2⌋ - c` in the form
  `2⌊(g+8)/2⌋ ≤ 28 + c` once `g ≤ 21` is known -/
  pairing : 2 * ((g + 8) / 2) ≤ 28 + c

/-- **Plug point for direction A.**  Given the arithmetic lemma of direction A
(in exactly the shape it is proved there, as a hypothesis, so nothing is
duplicated or assumed), the parity/second-descent data force `r = 28`.

The hypothesis `hA` is *not* an assumption about the curve: it is the pure-`ℕ`
statement that direction A proves.  Supplying a `ParityData` is the open
arithmetic-geometry work. -/
theorem rank_eq_of_parityData (D : ParityData)
    (hA : ∀ r v w g c : ℕ, 28 ≤ r → r ≤ w → v = w + c → v ≤ g + 8 →
      Even v → Even c → 2 * ((g + 8) / 2) ≤ 28 + c → r = 28) :
    D.r = 28 :=
  hA D.r D.v D.w D.g D.c D.r_lower D.r_le_w D.v_eq D.v_le D.v_even D.c_even D.pairing

/-- **Non-vacuity of the register**: the numeric part of `ParityData` is
satisfiable, so the reduction is not vacuous.  (This is an audit of the
hypothesis bundle, not a statement about the curve: no elliptic curve is
constructed here.) -/
theorem parityData_numeric_satisfiable :
    ∃ (r v w g c : ℕ), 28 ≤ r ∧ r ≤ w ∧ v = w + c ∧ v ≤ g + 8 ∧
      Even v ∧ Even c ∧ 2 * ((g + 8) / 2) ≤ 28 + c :=
  ⟨28, 28, 28, 20, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨14, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩

/-! ## 7. Obligation list, as a value

A machine-readable list of the open inputs, each tagged with the direction that
must supply it.  Its only formal content is that it exists; the audit report
`.ultramath/smx33yab0/m4/audit/report.md` says which of them is discharged in
which member's draft. -/

/-- One open input of the reduction. -/
structure Obligation where
  /-- short identifier -/
  id : String
  /-- which direction must supply it -/
  owner : String
  /-- is it discharged by a compiled Lean theorem in this collection? -/
  discharged : Bool

/-- The register of open inputs at the time this index was written. -/
def obligations : List Obligation :=
  [ ⟨"lower bound 28 ≤ finrank", "prior artifact checks/LowerBoundLocal.lean", true⟩,
    ⟨"upper bound finrank ≤ 28", "OPEN -- the exact remaining obligation", false⟩,
    ⟨"E[2](ℚ) = 0", "m4: two_torsion_eq_zero / curve_noTwoTorsion; independently m1: Elkies28.elk28_no_two_torsion", true⟩,
    ⟨"root number +1 ⇒ v even", "A: arithmetic-geometry input (m8 DescentParity takes it as a hypothesis)", false⟩,
    ⟨"r ≤ w (Sel₄/Sel₂ comparison)", "A: arithmetic-geometry input", false⟩,
    ⟨"v ≤ g + 8 (Brumer–Kramer)", "A: arithmetic-geometry input", false⟩,
    ⟨"h < 2^22 ⇒ g ≤ 21", "B: m7 Elkies28.ClassCount.twoRank_le_twentyone_of_card_lt", true⟩,
    ⟨"v_2(h) ≠ g warning witness", "B: m7 Elkies28.ClassCount.exists_twoRank_ne_factorization", true⟩,
    ⟨"unit index J/i and regulator identity", "B: m6 LatticePair.classUnitIdentity (+ drop-in)", true⟩,
    ⟨"factor base generates C/2C", "B: finite F_2 duality criterion (m7/m6 partial)", false⟩,
    ⟨"17×18 F_2 matrix injective (ker φ = ⊥)", "C: m3 Elkies28F2.ker_phi, matrix checked entry-by-entry against the data", true⟩,
    ⟨"L ∩ 2E(ℚ) = 2L for the 17 K3 sections", "C: m3 Elkies28Certificate.half_saturation_of_seventeen, conditional on HasLocalModTwoData17", false⟩,
    ⟨"h < 2^22 (analytic class-number input)", "OPEN -- not established", false⟩]

theorem obligations_length : obligations.length = 13 := rfl

end Elkies28M4

/-! ## Axiom audit -/

#print axioms Elkies28M4.curve_b₂_b₆
#print axioms Elkies28M4.curve_Δ
#print axioms Elkies28M4.curve_Δ_ne_zero
#print axioms Elkies28M4.curveIsElliptic
#print axioms Elkies28M4.two_pow_21
#print axioms Elkies28M4.two_pow_22
#print axioms Elkies28M4.four_mul_two_pow_20
#print axioms Elkies28M4.div2_curve_eq
#print axioms Elkies28M4.div2_no_root_mod_23
#print axioms Elkies28M4.cubM_mul_four
#print axioms Elkies28M4.cubMi_no_root_mod_23
#print axioms Elkies28M4.cubM_int
#print axioms Elkies28M4.cubM_no_root
#print axioms Elkies28M4.div2_no_rat_root
#print axioms Elkies28M4.div2_eq_zero_of_negY
#print axioms Elkies28M4.two_torsion_eq_zero
#print axioms Elkies28M4.two_torsion_eq_zero_add
#print axioms Elkies28M4.curve_noTwoTorsion
#print axioms Elkies28M4.rank_eq_28_of_bounds
#print axioms Elkies28M4.rank_eq_of_parityData
#print axioms Elkies28M4.parityData_numeric_satisfiable
#print axioms Elkies28M4.obligations_length
