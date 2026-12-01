/-
DKSW, arXiv:2310.16399v1, p.9: the minus-part group-ring algebra in a
RATIONALIZED module model. This is not a direct formalization of the integral
coefficient/action used in Theorem 1.2. The paper's scaled Stickelberger
coefficient belongs to an integral minus ring, while the ideal/divisor group
has its full-ring action. These are distinct objects. `DKSWP9Audit.lean`
proves that the Q-algebra hypothesis excludes the intended nontrivial finite
class group and integral free divisor lattice, and supplies the corrected
integral-lift variant. The source passage whose algebraic shape is modeled is:

  "Theorem 2.4 implies that Θ_{S,T}/2^{n-1} annihilates the class of P in
   Cl^T(H)^-.  We may therefore write
        P^{Θ_{S,T}/2^{n-1}} = (z) a^{1+c}                                   (10)
   where z ≡ 1 (mod T) ... Applying 1-c to (10), writing u = z^{1-c}, and noting
   (1-c)Θ_{S,T} = 2Θ_{S,T}, we obtain
        P^{Θ_{S,T}/2^{n-2}} = (u)                                          (11)
   where u ≡ 1 (mod T) and u has absolute value 1 under every complex embedding."

Since Cl^T(H)^- = Cl^T(H)/(1+c)Cl^T(H), "annihilates the class of P in the minus
quotient" says Θ_{S,T}/2^{n-1}·[P] lies in (1+c)·Cl^T(H).  That is the factor
a^{1+c} of (10).  Exactly two algebraic facts carry (10) over to (11):

  (i)  (1 - c)(1 + c) = 0             -- kills the a^{1+c} term,
  (ii) (1 + c)Θ = 0  ->  (1-c)Θ = 2Θ  -- changes the exponent n-1 into n-2.

Both are proved below for `c` with `c*c = 1`, without commutativity and without
any hypothesis on 2 (fact (ii) does not even need `c*c = 1`: only `cΘ = -Θ`).
They are then combined into `p9_main`, a rationalized module version of
(10) ⇒ (11) with the power of 2 explicit.

WHAT THIS FILE DOES NOT DO.  It does not prove DKSW Thm 1.1 or Thm 1.2; it does
not touch the n = 1 case (F = Q, cited in the paper as Stickelberger's theorem);
it does not construct a fractional ideal, class group, Stickelberger element, or
unit; and it says nothing about any particular number field.

**Integral-interface warning.** The source's ideal/divisor group is a genuine
free abelian `Z[G]`-module, and its full-ring correction term `(1+c)a` is
essential. This file instead assumes `A` is a `Q`-algebra and `[Module A V]`.
These hypotheses restrict `V` to be rational-divisible, so cannot be chosen
consistently with that intended integral class/divisor group; in particular
every finite such `V` is subsingleton and no such structure exists on `Z`.
Consequently `p9_main`, despite its valid algebraic proof, is not by itself a
source-faithful integral unit construction. The literal replacement
`DKSW.P9.Audit.p9_main_integral` acts with the full coefficient ring and must
not be replaced by an action of the minus quotient on the ideal group.
No axiom, no `sorry`.
-/
import Mathlib

namespace DKSW.P9

set_option linter.unusedSectionVars false

/-! ### 1. The two ring identities, and their character readings -/

section RingCore

variable {A : Type*} [Ring A] {c Θ : A}

/-- `(1 + c)(1 - c) = 0` for an involution `c`.  In DKSW this is why the `a^{1+c}`
of (10) disappears when `1 - c` is applied. -/
theorem plus_mul_minus (hc : c * c = 1) : (1 + c) * (1 - c) = 0 := by
  have h : (1 + c) * (1 - c) = 1 - c * c := by
    rw [add_mul, one_mul, mul_sub, mul_one]
    abel
  rw [h, hc, sub_self]

/-- The same with the factors exchanged. -/
theorem minus_mul_plus (hc : c * c = 1) : (1 - c) * (1 + c) = 0 := by
  have h : (1 - c) * (1 + c) = 1 - c * c := by
    rw [sub_mul, one_mul, mul_add, mul_one]
    abel
  rw [h, hc, sub_self]

/-- **The step `(1-c)Θ = 2Θ` of p.9**, in the sharpest form: it needs only that
`Θ` is killed by `1 + c`, i.e. that `Θ` lies in the minus part
`Z[G]^- = Z[G]/(1+c)`.  No hypothesis on `c * c`. -/
theorem minus_mul_eq_two_mul (h : (1 + c) * Θ = 0) : (1 - c) * Θ = 2 * Θ := by
  have h' : Θ + c * Θ = 0 := by
    rw [add_mul, one_mul] at h
    exact h
  have hcΘ : c * Θ = -Θ := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h'
  have hd : (1 - c) * Θ = Θ - c * Θ := by rw [sub_mul, one_mul]
  rw [hd, hcΘ, sub_neg_eq_add]
  exact (two_mul Θ).symm

/-- Mirror image: if `Θ` is killed by `1 - c` (the plus part `Z[G]^+`), then
`1 + c` acts on it as `2`.  The two conventions are exchanged by `c ↦ -c`, so a
dictionary that picks `Z[G]^-` must also fix which character of a `C_2` it calls
trivial -- this is the whole content of the sign choice. -/
theorem plus_mul_eq_two_mul (h : (1 - c) * Θ = 0) : (1 + c) * Θ = 2 * Θ := by
  have h' : Θ - c * Θ = 0 := by
    rw [sub_mul, one_mul] at h
    exact h
  have hcΘ : c * Θ = Θ := (sub_eq_zero.mp h').symm
  have hd : (1 + c) * Θ = Θ + c * Θ := by rw [add_mul, one_mul]
  rw [hd, hcΘ]
  exact (two_mul Θ).symm

/-- At an **odd** character, i.e. a ring hom `f` with `f c = -1`, the element
`1 + c` evaluates to `0`: the minus part sees odd characters and imposes no
integral constraint on them. -/
theorem sign_char_annihilates_plus {B : Type*} [Ring B] (f : A →+* B) (hf : f c = -1) :
    f (1 + c) = 0 := by
  rw [map_add, map_one, hf, add_neg_eq_zero]

/-- At an **odd** character, `1 - c` evaluates to `2`: this is the factor 2 by
which the exponent of p.9 doubles, and it is *not* a 2-adic artifact. -/
theorem sign_char_one_sub_eq_two {B : Type*} [Ring B] (f : A →+* B) (hf : f c = -1) :
    f (1 - c) = 2 := by
  rw [map_sub, map_one, hf, sub_neg_eq_add]
  norm_num

/-- At a character with `f c = 1` (for a `C_2`: the **trivial** character, and
also every character when the coefficient ring has characteristic 2), the unit
exponent `1 - c` of p.9 evaluates to `0`.  So the element `u = z^{1-c}` of (11)
has trivial character value `z^{0} = 1`, independently of `z`: the χ = 1 row of
Brumer--Stark is automatic for any unit produced this way. -/
theorem trivial_char_annihilates_minus {B : Type*} [Ring B] (f : A →+* B) (hf : f c = 1) :
    f (1 - c) = 0 := by
  rw [map_sub, map_one, hf, sub_self]

/-- Consequence: at the trivial character an element of the minus part evaluates
to `0` as soon as the value ring has no 2-torsion (e.g. any `ℚ`-algebra, `ℤ`,
`ℂ`).  So the minus part carries no characteristic-0 information at χ = 1; at
`p = 2` the trivial-character component has to come from outside `Z_p[G]^-`. -/
theorem trivial_char_two_torsion {B : Type*} [Ring B] (f : A →+* B) (hf : f c = 1)
    (h : (1 + c) * Θ = 0) : 2 * f Θ = 0 := by
  have h2 := congrArg f h
  simp only [map_mul, map_add, map_one, map_zero] at h2
  rw [hf, one_add_one_eq_two] at h2
  exact h2

/-- Version with the 2-torsion excluded. -/
theorem trivial_char_eq_zero {B : Type*} [Ring B] [NoZeroSMulDivisors ℕ B]
    (f : A →+* B) (hf : f c = 1) (h : (1 + c) * Θ = 0) : f Θ = 0 := by
  have h2 := trivial_char_two_torsion f hf h
  have h2' : (2 : ℕ) • f Θ = 0 := by
    rw [nsmul_eq_mul, Nat.cast_ofNat]
    exact h2
  rcases smul_eq_zero.mp h2' with h0 | h0
  · exact absurd h0 (by norm_num)
  · exact h0

end RingCore

/-! ### 2. (10) ⇒ (11), in module form

`x` is the class of `P`, `z` the principal ideal `(z)`, `y` the ideal `a`, and
`Θ • x = z + (1 + c) • y` is (10) with the rational scaling of the exponent kept
explicit.  §2.1 needs only a ring acting on an abelian group; §2.2 adds the
`ℚ`-algebra needed to write `2^{-(n-1)}`. -/

/-- Rational bookkeeping: multiplying the exponent `1 - n` by `2` gives `2 - n`. -/
theorem two_mul_two_zpow (n : ℕ) :
    (2 : ℚ) ^ (1 - (n : ℤ)) * 2 = (2 : ℚ) ^ (2 - (n : ℤ)) := by
  calc (2 : ℚ) ^ (1 - (n : ℤ)) * 2
      = (2 : ℚ) ^ (1 - (n : ℤ)) * (2 : ℚ) ^ (1 : ℤ) := by rw [zpow_one]
    _ = (2 : ℚ) ^ ((1 - (n : ℤ)) + 1) := by rw [zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
    _ = (2 : ℚ) ^ (2 - (n : ℤ)) := by
          congr 1
          ring

section ModuleForm

variable {A : Type*} [Ring A] {c Θ : A} {V : Type*} [AddCommGroup V] [Module A V]

/-- The `a^{1+c}` term of (10) is annihilated by `1 - c`. -/
theorem smul_plus_smul_eq_zero (hc : c * c = 1) (y : V) :
    (1 - c) • ((1 + c) • y) = 0 := by
  rw [← mul_smul, minus_mul_plus hc, zero_smul]

/-- `1 - c` doubles the exponent of a minus-part element. -/
theorem p9_exponent_doubles (hΘ : (1 + c) * Θ = 0) (x : V) :
    (1 - c) • (Θ • x) = 2 • (Θ • x) := by
  rw [← mul_smul, minus_mul_eq_two_mul hΘ, two_mul, add_smul, two_nsmul]

end ModuleForm

section ModuleFormQ

variable {A : Type*} [CommRing A] [Algebra ℚ A] {c Θ : A}
  {V : Type*} [AddCommGroup V] [Module A V]

/-- Scalar form on a `ℚ`-algebra: `1 - c` sends `2^{-(n-1)}·Θ` to `2^{-(n-2)}·Θ`
whenever `Θ` is in the minus part.  The factor is explicitly transported by
`algebraMap ℚ A`.  For a `p`-adic realization one first works in `Q_p[G]` (or
its quotient), because denominators genuinely occur in the paper.  The later
integral part of the argument must keep track of any projection back to `Z_p`;
this section does not assert a `Z_p`-algebra structure on an arbitrary ring. -/
theorem p9_exponent_halves (Θ : A) (hΘ : (1 + c) * Θ = 0) (n : ℕ) :
    (1 - c) * (algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) * Θ)
      = algebraMap ℚ A ((2 : ℚ) ^ (2 - (n : ℤ))) * Θ := by
  have h2 : (1 - c) * Θ = 2 * Θ := minus_mul_eq_two_mul hΘ
  have h2eq : (2 : A) = algebraMap ℚ A 2 := (map_ofNat (algebraMap ℚ A) 2).symm
  have hq : algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) * (2 : A)
      = algebraMap ℚ A ((2 : ℚ) ^ (2 - (n : ℤ))) := by
    rw [h2eq, ← map_mul, ← two_mul_two_zpow n]
  calc (1 - c) * (algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) * Θ)
      = algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) * ((1 - c) * Θ) := by ring
    _ = algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) * (2 * Θ) := by rw [h2]
    _ = (algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) * 2) * Θ := by ring
    _ = algebraMap ℚ A ((2 : ℚ) ^ (2 - (n : ℤ))) * Θ := by rw [hq]

/-- `1 - c` applied to the scaled exponent `2^{-(n-1)}·(Θ • x)`. -/
theorem p9_scaled (hΘ : (1 + c) * Θ = 0) (x : V) (n : ℕ) :
    (1 - c) • (algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) • (Θ • x))
      = algebraMap ℚ A ((2 : ℚ) ^ (2 - (n : ℤ))) • (Θ • x) := by
  calc (1 - c) • (algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) • (Θ • x))
      = ((1 - c) * algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) * Θ) • x := by
        rw [← mul_smul, ← mul_smul]
    _ = (algebraMap ℚ A ((2 : ℚ) ^ (2 - (n : ℤ))) * Θ) • x := by
        rw [mul_assoc, p9_exponent_halves Θ hΘ n]
    _ = algebraMap ℚ A ((2 : ℚ) ^ (2 - (n : ℤ))) • (Θ • x) := by
        rw [mul_smul]

/-- **(10) ⇒ (11) of p.9.**  If `Θ` lies in the minus part, then from
`P^{Θ/2^{n-1}} = z·a^{1+c}` one obtains `P^{Θ/2^{n-2}} = z^{1-c}`: the `a` factor
is annihilated and the exponent is doubled, exactly as stated in the paper. -/
theorem p9_main (hc : c * c = 1) (hΘ : (1 + c) * Θ = 0) (n : ℕ) (x z y : V)
    (h10 : algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) • (Θ • x) = z + (1 + c) • y) :
    algebraMap ℚ A ((2 : ℚ) ^ (2 - (n : ℤ))) • (Θ • x) = (1 - c) • z := by
  calc algebraMap ℚ A ((2 : ℚ) ^ (2 - (n : ℤ))) • (Θ • x)
      = (1 - c) • (algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) • (Θ • x)) :=
        (p9_scaled hΘ x n).symm
    _ = (1 - c) • (z + (1 + c) • y) := by rw [h10]
    _ = (1 - c) • z := by rw [smul_add, smul_plus_smul_eq_zero hc, add_zero]

end ModuleFormQ

/-! ### 3. What the *shape* `u = z^{1-c}` alone already gives

Two of the three bullets of Theorem 1.1 are automatic for the element (11)
produces: the `T`-congruence, and the complex absolute values.  Only the
character-sum bullet carries arithmetic content.  (The archimedean input
`φ(σ z) = conj (φ z)` for a complex embedding `φ` and `σ = c` is the standard
compatibility of complex conjugation with the embedding; it is taken as a
hypothesis here and is *not* proved in this file.) -/

section Shape

variable {R : Type*} [CommRing R] {σ : R ≃+* R} {I : Ideal R}

/-- An automorphism preserving `I` preserves the congruence `≡ 1 (mod I)`. -/
theorem map_sub_one_mem (hσ : Ideal.map σ.toRingHom I = I) {z : R} (hz : z - 1 ∈ I) :
    σ z - 1 ∈ I := by
  have h : σ z - 1 = σ (z - 1) := by rw [map_sub, map_one]
  rw [h, ← hσ]
  exact Ideal.mem_map_of_mem σ.toRingHom hz

/-- The inverse of a unit congruent to `1` is congruent to `1`. -/
theorem inv_sub_one_mem {u : Rˣ} (hu : (u : R) - 1 ∈ I) : ((u⁻¹ : Rˣ) : R) - 1 ∈ I := by
  have h : ((u⁻¹ : Rˣ) : R) - 1 = -(((u⁻¹ : Rˣ) : R) * ((u : R) - 1)) := by
    rw [mul_sub, Units.inv_mul]
    ring
  rw [h]
  exact I.neg_mem (I.mul_mem_left _ hu)

/-- A quotient of two units congruent to `1` is congruent to `1`. -/
theorem unit_mul_inv_sub_one_mem {v u : Rˣ} (hv : (v : R) - 1 ∈ I) (hu : (u : R) - 1 ∈ I) :
    ((v * u⁻¹ : Rˣ) : R) - 1 ∈ I := by
  rw [Units.val_mul]
  have huu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
  have h : (v : R) * ((u⁻¹ : Rˣ) : R) - 1
      = (((v : R) - 1) - ((u : R) - 1)) * ((u⁻¹ : Rˣ) : R) := by
    linear_combination huu
  rw [h]
  exact I.mul_mem_right _ (I.sub_mem hv hu)

/-- **The `T`-congruence `u ≡ 1 (mod T)` of (11) is automatic**: `z ≡ 1` implies
`σ z ≡ 1`, hence `z · (σ z)^{-1} ≡ 1`.  In DKSW `z ≡ 1 (mod T)` comes from (10),
`σ = c`, and `I = ∏_{q ∈ T} q O_H`. -/
theorem star_unit_sub_one_mem (hσ : Ideal.map σ.toRingHom I = I) {z : Rˣ}
    (hz : (z : R) - 1 ∈ I) :
    ((z * (Units.map σ.toRingHom z)⁻¹ : Rˣ) : R) - 1 ∈ I :=
  unit_mul_inv_sub_one_mem hz (by simpa [Units.coe_map] using map_sub_one_mem hσ hz)

end Shape

/-- **The complex absolute values in (11) are automatic**: `|w / conj w| = 1`.
`w` is `φ z` for a complex embedding `φ`; the only arithmetic input is
`φ(z^c) = conj (φ z)`, which is not proved here. -/
theorem norm_mul_star_inv (w : ℂ) (hw : w ≠ 0) : ‖w * (star w)⁻¹‖ = 1 := by
  rw [norm_mul, norm_inv, norm_star, mul_inv_cancel₀]
  exact norm_ne_zero_iff.mpr hw

/-! ### 4. Models: non-vacuity, sharpness of the 2-torsion, and the p = 2 collapse

`Z[C_2] ≅ Z × Z` via `c ↦ (1,-1)`; the first coordinate is the trivial character
and the second the sign character. -/

namespace Models

/-- Complex conjugation in `Z[C_2]`, and in `Q[C_2]`. -/
def conjZ : ℤ × ℤ := (1, -1)

theorem conjZ_mul_self : conjZ * conjZ = 1 := by decide

theorem conjZ_plus_ne_zero : (1 + conjZ : ℤ × ℤ) ≠ 0 := by decide

theorem conjZ_minus_ne_zero : (1 - conjZ : ℤ × ℤ) ≠ 0 := by decide

theorem conjZ_zero_divisors : (1 + conjZ) * (1 - conjZ) = (0 : ℤ × ℤ) :=
  plus_mul_minus conjZ_mul_self

/-- `1 - c` is multiplication by `2` on the minus part and `0` on the plus part:
`1 - c = 2` holds only after restricting to `Z[G]^-`. -/
theorem conjZ_minus_acts :
    ∀ Θ : ℤ × ℤ, (1 + conjZ) * Θ = 0 → (1 - conjZ) * Θ = 2 * Θ :=
  fun _ h => minus_mul_eq_two_mul h

/-- The trivial character of `Z[C_2]`. -/
theorem conjZ_trivial_reads_zero : (Prod.fst (1 - conjZ) : ℤ) = 0 := by decide

/-- The sign character of `Z[C_2]`. -/
theorem conjZ_sign_reads_two : (Prod.snd (1 - conjZ) : ℤ) = 2 := by decide

/-- The `2`-torsion in `trivial_char_two_torsion` is sharp.  In `Z × Z/2` with
`c = (1,-1)` (so `c² = 1`, and the second coordinate sees `c ≡ 1 mod 2`), the
minus-part element `Θ = (0,1)` has `(1+c)Θ = 0` while its trivial-character value
is `1 ≠ 0`, killed only by `2`. -/
def cMod2 : ℤ × ZMod 2 := (1, -1)

theorem cMod2_mul_self : cMod2 * cMod2 = 1 := by decide

theorem cMod2_torsion : ((1 : ℤ × ZMod 2) + cMod2) * ((0 : ℤ), (1 : ZMod 2)) = 0 := by
  decide

theorem cMod2_value_trivial_zero : (Prod.fst ((0 : ℤ), (1 : ZMod 2)) : ℤ) = 0 := by decide

theorem cMod2_value_sign_ne_zero : (Prod.snd ((0 : ℤ), (1 : ZMod 2)) : ZMod 2) ≠ 0 := by decide

/-- Instantiating `trivial_char_two_torsion`: in `Z × Z/2` the sign character is
indistinguishable from the trivial one, and the general lemma is sharp there. -/
theorem cMod2_sharp :
    (2 : ZMod 2) * (RingHom.snd ℤ (ZMod 2)) ((0 : ℤ), (1 : ZMod 2)) = 0 :=
  trivial_char_two_torsion (RingHom.snd ℤ (ZMod 2)) (by decide) cMod2_torsion

theorem cMod2_value_two_torsion :
    (2 : ZMod 2) * Prod.snd ((0 : ℤ), (1 : ZMod 2)) = 0 := by decide

/-- In characteristic `2` the two characters of a `C_2` coincide: with `c = 1` in
`ZMod 2 × ZMod 2`, `1 + c = 1 - c`.  A dictionary that distinguishes the trivial
character from a sign character at `p = 2` therefore cannot do so inside `Z/2[G]`. -/
theorem char_two_collapse :
    ((1 : ZMod 2 × ZMod 2) + (1, -1)) = (1 - (1, -1) : ZMod 2 × ZMod 2) := by
  decide

end Models

/-! ### 5. Axiom footprint -/

#print axioms DKSW.P9.plus_mul_minus
#print axioms DKSW.P9.minus_mul_eq_two_mul
#print axioms DKSW.P9.plus_mul_eq_two_mul
#print axioms DKSW.P9.sign_char_one_sub_eq_two
#print axioms DKSW.P9.trivial_char_annihilates_minus
#print axioms DKSW.P9.trivial_char_eq_zero
#print axioms DKSW.P9.p9_exponent_halves
#print axioms DKSW.P9.p9_main
#print axioms DKSW.P9.Models.conjZ_zero_divisors
#print axioms DKSW.P9.Models.cMod2_torsion
#print axioms DKSW.P9.Models.cMod2_sharp
#print axioms DKSW.P9.star_unit_sub_one_mem
#print axioms DKSW.P9.norm_mul_star_inv

end DKSW.P9

noncomputable section
open scoped BigOperators

namespace DKSW.C2Orbit

abbrev C2 := ZMod 2
abbrev G := Multiplicative C2
abbrev A := MonoidAlgebra ℚ G

def c : G := Multiplicative.ofAdd 1
def cA : A := MonoidAlgebra.single c 1

def orbitDivisor (a b : ℚ) : A :=
  MonoidAlgebra.single 1 a + MonoidAlgebra.single c b

@[simp] theorem c_mul_self : c * c = 1 := by decide
@[simp] theorem c_ne_one : c ≠ 1 := by decide

@[simp] theorem cA_mul_self : cA * cA = 1 := by
  simp [cA, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]

@[simp] theorem orbitDivisor_coeff_one (a b : ℚ) :
    (orbitDivisor a b).coeff 1 = a := by
  simp [orbitDivisor, c_ne_one]

@[simp] theorem orbitDivisor_coeff_c (a b : ℚ) :
    (orbitDivisor a b).coeff c = b := by
  simp [orbitDivisor, c_ne_one]

/-- The inverse-Frobenius character sum for a rational divisor on the regular
C2 orbit.  The chosen prime is the identity and the group acts by translation. -/
def orbitReading (χ : G →* ℂˣ) (D : A) : ℂ :=
  ∑ g : C2, (χ (Multiplicative.ofAdd g) : ℂ) *
    ((D.coeff (Multiplicative.ofAdd (-g)) : ℚ) : ℂ)

theorem orbitReading_orbitDivisor (χ : G →* ℂˣ) (a b : ℚ) :
    orbitReading χ (orbitDivisor a b) =
      (a : ℂ) + (χ c : ℂ) * (b : ℂ) := by
  unfold orbitReading
  refine (Fin.sum_univ_two (fun g : C2 =>
    (χ (Multiplicative.ofAdd g) : ℂ) *
      ((orbitDivisor a b).coeff (Multiplicative.ofAdd (-g)) : ℂ))).trans ?_
  change
    (χ (Multiplicative.ofAdd (0 : C2)) : ℂ) *
        ((orbitDivisor a b).coeff (Multiplicative.ofAdd (-(0 : C2))) : ℂ) +
      (χ (Multiplicative.ofAdd (1 : C2)) : ℂ) *
        ((orbitDivisor a b).coeff (Multiplicative.ofAdd (-(1 : C2))) : ℂ) = _
  have h0 : (Multiplicative.ofAdd (0 : C2) : G) = 1 := rfl
  have h1 : (Multiplicative.ofAdd (1 : C2) : G) = c := rfl
  have hn0 : (Multiplicative.ofAdd (-(0 : C2)) : G) = 1 := by decide
  have hn1 : (Multiplicative.ofAdd (-(1 : C2)) : G) = c := by decide
  rw [h0, h1, hn0, hn1, orbitDivisor_coeff_one, orbitDivisor_coeff_c]
  simp

/-- Applying `1-c` to `a·P+b·(cP)` gives
`(a-b)·P+(b-a)·(cP)`.  This is the regular place action, not the
character-coordinate product action. -/
theorem minus_orbitDivisor (a b : ℚ) :
    (1 - cA) * orbitDivisor a b = orbitDivisor (a - b) (b - a) := by
  simp only [sub_mul, one_mul, orbitDivisor, cA, mul_add,
    MonoidAlgebra.single_mul_single, one_mul, c_mul_self]
  ext g
  simp [Finsupp.single_apply]
  ring

/-- The character sum left by the p.9 unit shape vanishes at the trivial
character and doubles at an odd character. -/
theorem orbitReading_minus (χ : G →* ℂˣ) (a b : ℚ) :
    orbitReading χ ((1 - cA) * orbitDivisor a b) =
      ((a : ℂ) - (b : ℂ)) * (1 - (χ c : ℂ)) := by
  rw [minus_orbitDivisor, orbitReading_orbitDivisor]
  push_cast
  ring

theorem orbitReading_minus_trivial (χ : G →* ℂˣ) (hχ : χ c = 1) (a b : ℚ) :
    orbitReading χ ((1 - cA) * orbitDivisor a b) = 0 := by
  rw [orbitReading_minus, hχ]
  simp

theorem orbitReading_minus_odd (χ : G →* ℂˣ) (hχ : χ c = -1) (a b : ℚ) :
    orbitReading χ ((1 - cA) * orbitDivisor a b) = 2 * ((a : ℂ) - (b : ℂ)) := by
  rw [orbitReading_minus, hχ]
  simp
  ring

/-- Every complex character of C2 is either even or odd. -/
theorem character_c_eq_one_or_neg (χ : G →* ℂˣ) :
    χ c = 1 ∨ χ c = -1 := by
  have hsq : (χ c : ℂ) ^ 2 = 1 := by
    rw [pow_two, ← Units.val_mul, ← map_mul, c_mul_self, map_one, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h | h
  · left
    exact Units.ext h
  · right
    exact Units.ext h

/-- An explicit odd character makes the second case nonvacuous. -/
def signIntCharacter : G →* ℤˣ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by decide
  map_mul' := by decide

def signCharacter : G →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp signIntCharacter

@[simp] theorem signCharacter_c : signCharacter c = -1 := by
  apply Units.ext
  simp [signCharacter, signIntCharacter, c]

example (a b : ℚ) :
    orbitReading signCharacter ((1 - cA) * orbitDivisor a b) =
      2 * ((a : ℂ) - (b : ℂ)) :=
  orbitReading_minus_odd signCharacter signCharacter_c a b

#print axioms DKSW.C2Orbit.orbitReading_orbitDivisor
#print axioms DKSW.C2Orbit.minus_orbitDivisor
#print axioms DKSW.C2Orbit.orbitReading_minus
#print axioms DKSW.C2Orbit.character_c_eq_one_or_neg
#print axioms DKSW.C2Orbit.signCharacter_c

end DKSW.C2Orbit

namespace DKSW.C2Orbit

/-- Direct specialization of retained `DKSW.P9.p9_main` to the regular C2 prime
orbit.  If equation (10) has z-divisor `aP+b(cP)`, then the unit divisor in the
conclusion of (11) has inverse-Frobenius character reading
`(a-b)(1-χ(c))`.  Thus the reading is zero at the trivial character and
`2(a-b)` at the odd character; this is an actual valuation consequence of
`p9_main`, not merely the ring identity `(1+c)(1-c)=0`. -/
theorem p9_main_orbitReading
    (Θ : A) (hΘ : (1 + cA) * Θ = 0) (n : ℕ) (x y : A) (a b : ℚ)
    (h10 : algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) • (Θ • x) =
      orbitDivisor a b + (1 + cA) • y)
    (χ : G →* ℂˣ) :
    orbitReading χ (algebraMap ℚ A ((2 : ℚ) ^ (2 - (n : ℤ))) • (Θ • x)) =
      ((a : ℂ) - (b : ℂ)) * (1 - (χ c : ℂ)) := by
  have hmain := DKSW.P9.p9_main (A := A) (c := cA)
    cA_mul_self hΘ n x (orbitDivisor a b) y h10
  rw [hmain, smul_eq_mul, minus_orbitDivisor, orbitReading_orbitDivisor]
  push_cast
  ring

/-- The explicit source-divisor equality obtained in the proof of
`p9_main_orbitReading`, retained separately to expose the complete interface. -/
theorem p9_main_orbit_divisor
    (Θ : A) (hΘ : (1 + cA) * Θ = 0) (n : ℕ) (x y : A) (a b : ℚ)
    (h10 : algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) • (Θ • x) =
      orbitDivisor a b + (1 + cA) • y) :
    algebraMap ℚ A ((2 : ℚ) ^ (2 - (n : ℤ))) • (Θ • x) =
      orbitDivisor (a - b) (b - a) := by
  have hmain := DKSW.P9.p9_main (A := A) (c := cA)
    cA_mul_self hΘ n x (orbitDivisor a b) y h10
  rw [hmain, smul_eq_mul, minus_orbitDivisor]

/-- Even-character consequence of the p.9 unit shape on the C2 orbit. -/
theorem p9_main_orbitReading_even
    (Θ : A) (hΘ : (1 + cA) * Θ = 0) (n : ℕ) (x y : A) (a b : ℚ)
    (h10 : algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) • (Θ • x) =
      orbitDivisor a b + (1 + cA) • y)
    (χ : G →* ℂˣ) (hχ : χ c = 1) :
    orbitReading χ (algebraMap ℚ A ((2 : ℚ) ^ (2 - (n : ℤ))) • (Θ • x)) = 0 := by
  rw [p9_main_orbitReading Θ hΘ n x y a b h10 χ, hχ]
  simp

/-- Odd-character consequence of the p.9 unit shape on the C2 orbit. -/
theorem p9_main_orbitReading_odd
    (Θ : A) (hΘ : (1 + cA) * Θ = 0) (n : ℕ) (x y : A) (a b : ℚ)
    (h10 : algebraMap ℚ A ((2 : ℚ) ^ (1 - (n : ℤ))) • (Θ • x) =
      orbitDivisor a b + (1 + cA) • y)
    (χ : G →* ℂˣ) (hχ : χ c = -1) :
    orbitReading χ (algebraMap ℚ A ((2 : ℚ) ^ (2 - (n : ℤ))) • (Θ • x)) =
      2 * ((a : ℂ) - (b : ℂ)) := by
  rw [p9_main_orbitReading Θ hΘ n x y a b h10 χ, hχ]
  simp
  ring

#print axioms DKSW.C2Orbit.p9_main_orbitReading
#print axioms DKSW.C2Orbit.p9_main_orbit_divisor
#print axioms DKSW.C2Orbit.p9_main_orbitReading_even
#print axioms DKSW.C2Orbit.p9_main_orbitReading_odd

end DKSW.C2Orbit
