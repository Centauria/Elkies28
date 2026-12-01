/-
Independent audit of `DKSWP9MinusPart.lean` against DKSW arXiv:2310.16399v1,
section 2.2, equations (9)--(11).

The source coefficient `Θ / 2^(n-1)` belongs to the *integral* ring
`Z[G]^- = Z[G]/(1+c)`.  In contrast, `p9_main` assumes a `Q`-algebra `A`
and an `A`-module `V`.  The first results below make that interface
mismatch precise.  The last two give the integral version of the same
algebraic step, with no rational scalar action and no extra denominator
hypothesis.
-/
import DKSWP9MinusPart

namespace DKSW.P9.Audit

/-! ### The rational module hypothesis excludes the intended groups -/

section RationalObstruction

variable {A : Type*} [CommRing A] [Algebra ℚ A]
  {V : Type*} [AddCommGroup V] [Module A V]

include A

/-- Every element of a finite `V` satisfying the `p9_main` module hypotheses
is zero: the induced `Q`-module structure makes every element divisible,
while finite additive groups are torsion. -/
theorem finite_element_eq_zero [Finite V] (v : V) : v = 0 := by
  letI : Module ℚ V := Module.compHom V (algebraMap ℚ A)
  obtain ⟨n, hn, hnv⟩ := (isAddTorsion_of_finite v).exists_nsmul_eq_zero
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hnv' : (n : ℚ) • v = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact hnv
  exact (smul_eq_zero.mp hnv').resolve_left hnQ

/-- In particular, a finite ray-class group (or its minus quotient) cannot be
a nontrivial module over the rational-algebra base used by `p9_main`. -/
theorem finite_subsingleton [Finite V] : Subsingleton V := by
  constructor
  intro x y
  rw [finite_element_eq_zero (A := A) x, finite_element_eq_zero (A := A) y]

end RationalObstruction

/-- There is no `Q`-module structure on the additive group `Z`: a half of
`1` would be an integer whose double is `1`. -/
theorem no_rational_module_on_int (m : Module ℚ ℤ) : False := by
  letI : Module ℚ ℤ := m
  have hw : (2 : ℚ) • ((2⁻¹ : ℚ) • (1 : ℤ)) = 1 := by
    rw [← mul_smul]
    norm_num
  have htwo : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
  rw [htwo, Nat.cast_smul_eq_nsmul, two_nsmul] at hw
  omega

/-- Consequently the rational-algebra module hypothesis also excludes the
infinite-cyclic additive group, the local model of a free ideal/divisor group. -/
theorem no_qAlgebra_module_on_int {A : Type*} [CommRing A] [Algebra ℚ A]
    [Module A ℤ] : False := by
  letI : Module ℚ ℤ := Module.compHom ℤ (algebraMap ℚ A)
  exact no_rational_module_on_int (inferInstance : Module ℚ ℤ)

/-! ### Integral replacement for equations (10) => (11) -/

section IntegralReplacement

variable {A : Type*} [Ring A] {c δ ε : A}
  {V : Type*} [AddCommGroup V] [Module A V]

/-- The integral form of DKSW p.9, (10) => (11).  Here `A` is the full
integral coefficient ring (e.g. `Z[G]`), not its minus quotient.  The elements
`δ` and `ε` are integral lifts of the two quotient exponents, with the stated
compatibility.  Equation (10) is written additively in a genuine `A`-module,
with `z` standing for the principal ideal `(z)` and `y` for the ideal `a`. -/
theorem p9_main_integral (hc : c * c = 1) (hδε : (1 - c) * δ = ε)
    (x z y : V) (h10 : δ • x = z + (1 + c) • y) :
    ε • x = (1 - c) • z := by
  calc
    ε • x = (1 - c) • (δ • x) := by rw [← mul_smul, hδε]
    _ = (1 - c) • (z + (1 + c) • y) := by rw [h10]
    _ = (1 - c) • z := by
      rw [smul_add, DKSW.P9.smul_plus_smul_eq_zero hc, add_zero]

/-- Canonical choice of the second integral lift: `ε=(1-c)δ`.  After passage
to `Z[G]^-`, `minus_mul_eq_two_mul` identifies this class with `2δ`; no such
equality is asserted in the full ring acting on the ideal group. -/
theorem p9_main_integral_apply (hc : c * c = 1)
    (x z y : V) (h10 : δ • x = z + (1 + c) • y) :
    ((1 - c) * δ) • x = (1 - c) • z := by
  exact p9_main_integral hc rfl x z y h10

end IntegralReplacement

#print axioms DKSW.P9.p9_main
#print axioms DKSW.P9.Audit.finite_element_eq_zero
#print axioms DKSW.P9.Audit.finite_subsingleton
#print axioms DKSW.P9.Audit.no_rational_module_on_int
#print axioms DKSW.P9.Audit.no_qAlgebra_module_on_int
#print axioms DKSW.P9.Audit.p9_main_integral
#print axioms DKSW.P9.Audit.p9_main_integral_apply

end DKSW.P9.Audit
