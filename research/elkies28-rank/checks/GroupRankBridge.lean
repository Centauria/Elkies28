/-
Kernel-checked facts about the Elkies 2006 rank-28 curve, plus the ℤ-module bridge that any
proof of `Module.finrank ℤ elkies28.Point = 28` must pass through.

Swarm smx2wd0vc, member m4, direction d8 (formal-construction axis).
No `sorry`, no `native_decide`, no new axioms: only what `import Mathlib` provides.
-/
import Mathlib

namespace OMA

open WeierstrassCurve WeierstrassCurve.Affine

/-! ## The curve -/

/-- Elkies' rank-28 curve (2006), transcribed exactly as in
`FormalConjectures/Wikipedia/EllipticCurveRank.lean` at commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53. -/
def elkies28 : WeierstrassCurve ℚ where
  a₁ := 1
  a₂ := -1
  a₃ := 1
  a₄ := -20067762415575526585033208209338542750930230312178956502
  a₆ := 34481611795030556467032985690390720374855944359319180361266008296291939448732243429

/-- The discriminant, in factored form.  This is the factorization that the upstream file
records; here it is produced by kernel-checked evaluation, which also pins down the bad
primes: 2, 3, 5, 7, 11, 13, 17, 19 and the four large primes appearing below. -/
theorem Δ_elkies28 : elkies28.Δ =
    2 ^ 15 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3 *
    48463 * 20650099 * 315574902691581877528345013999136728634663121 *
    376018840263193489397987439236873583997122096511452343225772113000611087671413 := by
  rw [elkies28, Δ, b₂, b₄, b₆, b₈]; norm_num

/-- The curve is nonsingular, so `elkies28.Point` is the Mordell–Weil group of an elliptic curve
and Mathlib's `AddCommGroup` instance applies. -/
instance elkies28IsElliptic : elkies28.IsElliptic where
  isUnit := by rw [Δ_elkies28]; norm_num

theorem Δ_elkies28_ne_zero : elkies28.Δ ≠ 0 := by
  rw [Δ_elkies28]; norm_num

/-! ## The ℤ-module bridge

`Module.finrank ℤ A` is by definition the supremum of the cardinalities of ℤ-linearly
independent subsets of `A`, read back as a natural number.  The target therefore says exactly
that `E(ℚ)` has a maximal ℤ-linearly independent set of size 28, i.e. (given Mordell–Weil)
that the free part of `E(ℚ)` has rank 28.  The lemmas below are the two directions of that
translation that need no arithmetic input.
-/

/-- A single direction of the bridge: an additive isomorphism between the point group and `ℤ^28`
(equivalently: a ℤ-basis of the point group with 28 elements) gives `finrank = 28`. -/
theorem finrank_eq_of_addEquiv_int (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (e : WeierstrassCurve.Affine.Point E ≃+ (Fin 28 → ℤ)) :
    Module.finrank ℤ (WeierstrassCurve.Affine.Point E) = 28 := by
  rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The same statement for an arbitrary additive abelian group, in the shape in which
Mordell–Weil statements are usually available. -/
theorem finrank_eq_of_addEquiv_int' (A : Type*) [AddCommGroup A]
    (e : A ≃+ (Fin 28 → ℤ)) : Module.finrank ℤ A = 28 := by
  rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- **Torsion is invisible to the target.**  For any abelian group, `finrank ℤ` equals the
dimension of the rationalization `ℚ ⊗[ℤ] A`.  So the target `finrank ℤ E.Point = 28` says
exactly that `ℚ ⊗ E(ℚ)` is 28-dimensional — i.e. that the Mordell–Weil group has rank 28 —
and it is insensitive to the torsion subgroup: a curve with 28 points of infinite order and
any torsion subgroup satisfies it.  (The equation holds with no finiteness hypothesis.) -/
theorem finrank_int_eq_finrank_tensor_rat (A : Type*) [AddCommGroup A] :
    Module.finrank ℚ (TensorProduct ℤ ℚ A) = Module.finrank ℤ A :=
  IsBaseChange.finrank_eq (TensorProduct.isBaseChange (R := ℤ) (S := ℚ) (M := A))

/-- Consequence: the target implies the same statement for the rationalization, and conversely,
so the two formulations are interchangeable. -/
theorem finrank_int_eq_iff_tensor_rat (A : Type*) [AddCommGroup A] (n : ℕ) :
    Module.finrank ℤ A = n ↔ Module.finrank ℚ (TensorProduct ℤ ℚ A) = n := by
  rw [finrank_int_eq_finrank_tensor_rat]

/-- The target is not a `finrank = 0`-by-infinite-rank accident: it pins `Module.rank` down to the
finite cardinal 28.  So "`finrank ℤ E.Point = 28`" can only hold if the ℤ-rank of `E(ℚ)` is finite,
and it is then exactly 28 — the statement means what it says. -/
theorem rank_eq_of_finrank_eq (A : Type*) [AddCommGroup A]
    (h : Module.finrank ℤ A = 28) : Module.rank ℤ A = 28 := by
  have h' : Cardinal.toNat (Module.rank ℤ A) = 28 := h
  exact (Cardinal.toNat_eq_iff (n := 28) (by norm_num)).mp h'

/-- `b₂ = a₁² + 4a₂ = -3`, `b₆ = a₃² + 4a₆` for `elkies28`. -/
theorem b2_b6_elkies28 : elkies28.b₂ = -3 ∧
    elkies28.b₆ = 1 + 4 * 34481611795030556467032985690390720374855944359319180361266008296291939448732243429 := by
  constructor <;> (rw [elkies28]; norm_num [b₂, b₆])

/-- The 2-division cubic `4x³ + b₂x² + 2b₄x + b₆` of `elkies28` has **no root modulo 23**
(kernel-checked: `decide` over all 23 residues).  A rational root of an integer cubic reduces to a
root modulo every odd prime, so combined with this the curve has no rational 2-torsion, i.e.
`E[2](ℚ) = 0` and there is no rational 2-isogeny whose φ-descent could be run. -/
theorem two_division_cubic_no_root_mod_23 : ∀ x : ZMod 23,
    4 * x ^ 3 - 3 * x ^ 2 +
      (2 * (2 * (-20067762415575526585033208209338542750930230312178956502) + 1)) * x +
      (1 + 4 * 34481611795030556467032985690390720374855944359319180361266008296291939448732243429) ≠ 0 := by
  decide

/-- The upstream lower bound cannot give the target by order arithmetic alone: `28 ≤ r` does not
imply `r = 28`.  (Machine-checked instance of that failure.) -/
theorem lower_bound_does_not_imply_target :
    28 ≤ Module.finrank ℤ (Fin 29 → ℤ) ∧ Module.finrank ℤ (Fin 29 → ℤ) ≠ 28 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  norm_num

/-- The target is not vacuous: `ℤ^28` itself satisfies it. -/
theorem target_shape_satisfiable : Module.finrank ℤ (Fin 28 → ℤ) = 28 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end OMA

/-! ## Axiom audit -/

#print axioms OMA.Δ_elkies28
#print axioms OMA.elkies28IsElliptic
#print axioms OMA.finrank_int_eq_finrank_tensor_rat
#print axioms OMA.finrank_eq_of_addEquiv_int
#print axioms OMA.lower_bound_does_not_imply_target
#print axioms OMA.two_division_cubic_no_root_mod_23
