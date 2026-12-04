/-
Elkies28 — assembly of the compiled descent bound with the Brumer–Kramer-shaped
class-group data.

**What this file does.**  `NormalDescent.lean` (hash
`ef5b7e68f862382a660b042b7420898c715400bfbfed3a5e9004aba3096b9fd8`, compiled here
from a byte-identical copy) proves

  `finrank ℤ E(ℚ) ≤ dim_{𝔽₂} Additive (e28Normal.selmerGroupA (𝓞 ℚ) badPrimes)`,

with the Selmer space still written as an anonymous `letI`-expression.  This file
pins that space to a named type `ClosedSelmer`, proves the descent inequality for
it (`closedSelmer_descent`), and derives the exact target statement
`finrank ℤ E(ℚ) = 28` from the single numerical input `closedSelmerDim ≤ 28`
(`OMA.rank_elkies28_of_closedSelmerDim`).  It also records the
Brumer–Kramer-shaped version of that input over a cubic field `K`:
`closedSelmerDim ≤ classTorsionRank2 K + 8` and `classTorsionRank2 K ≤ 20`
(`ClosedSelmerClassData`, `OMA.rank_elkies28_of_classData`).

**What this file does not do.**  It does not prove `closedSelmerDim ≤ 28`, it does
not construct the cubic field `K28`, and it does not identify `selmerGroupA` with
the genuine `2`-Selmer group `Sel₂(E/ℚ)` of Brumer–Kramer / KSW.  Those remain
inputs; see `report.md` for the exact meaning of each.  No `sorry`, no new axiom,
no `native_decide`.

The compile/axiom log is `build.log`; every declaration below depends only on
`propext`, `Classical.choice`, `Quot.sound`.
-/
import NormalDescent

open WeierstrassCurve EllipticCurveRank NumberField

namespace ElkiesDescent

noncomputable section

/-! ## 1. The concrete closed Selmer space -/

local instance e28Normal_isCharNF_assembly : e28Normal.IsCharNeTwoNF :=
  WeierstrassCurve.toCharNeTwoNF_spec _

/-- The closed (`S`-)Selmer group of the characteristic-not-two normal form of the
Elkies curve, at the bad primes of that model, viewed as an `𝔽₂`-vector space.
Concretely it is the subgroup of `Aˣ/(Aˣ)²` (`A = ℚ[X]/(f)`) cut out by the local
square conditions outside `badPrimes`; `selmerZMod2Module` endows it with its
(canonical) `ZMod 2`-module structure, using that every element squares to `1`. -/
abbrev ClosedSelmer : Type :=
  Additive (e28Normal.selmerGroupA (𝓞 ℚ) (e28Normal.badPrimes (𝓞 ℚ)))

/-- The canonical `𝔽₂`-vector-space structure on the closed Selmer group. -/
instance closedSelmerModule : Module (ZMod 2) ClosedSelmer :=
  selmerZMod2Module (W := e28Normal) (R := 𝓞 ℚ) (e28Normal.badPrimes (𝓞 ℚ))

local instance closedSelmerFactorClassFinite (p : e28Normal.f.Factors) :
    Finite (ClassGroup (e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)) :=
  NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))

local instance closedSelmerFactorUnitsFG (p : e28Normal.f.Factors) :
    IsMulFG (e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
  NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))

/-- The closed Selmer group is finite (the class-group and unit-finiteness inputs
are the compiled Mathlib facts `finite_classGroup_integralClosure` and
`fg_units_integralClosure`, applied to the residue fields `ℚ[X]/(p)` of `f`). -/
instance closedSelmerFinite : Finite ClosedSelmer :=
  e28Normal.finite_selmerGroupA (𝓞 ℚ) (e28Normal.badPrimes (𝓞 ℚ))
    (e28Normal.finite_badPrimes (𝓞 ℚ))

/-- Its `𝔽₂`-dimension — the quantity the Brumer–Kramer/KSW bound controls. -/
def closedSelmerDim : ℕ :=
  Module.finrank (ZMod 2) ClosedSelmer

/-- **The compiled descent step**, now with a named target: the Mordell–Weil rank
of the original Elkies model is at most the `𝔽₂`-dimension of `ClosedSelmer`.
This is exactly `ElkiesDescent.rank_elkies28_le_normalSelmer` with the anonymous
`letI`-module replaced by the definitionally equal global instance
`closedSelmerModule`. -/
theorem closedSelmer_descent :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point ≤ closedSelmerDim := by
  simpa [closedSelmerDim, ClosedSelmer] using rank_elkies28_le_normalSelmer

/-! ## 2. The one numerical input, and the exact target -/

/-- **Unconditional lower bound on the closed Selmer dimension.**  The compiled
lower bound `28 ≤ finrank ℤ E(ℚ)` (`OMA.solution`, from the 28-point certificate)
and the compiled descent inequality force `28 ≤ closedSelmerDim`: the closed
`S`-Selmer group of the normal form is at least `28`-dimensional.  Thus the whole
remaining content of the upper bound is the matching inequality
`closedSelmerDim ≤ 28`; the two together are an exact squeeze. -/
theorem closedSelmerDim_ge_28 : 28 ≤ closedSelmerDim :=
  OMA.solution.trans closedSelmer_descent

/-- Cardinality form of the dimension (`Nat.card = 2 ^ finrank` for a finite
`𝔽₂`-vector space). -/
theorem closedSelmer_natCard : Nat.card ClosedSelmer = 2 ^ closedSelmerDim := by
  rw [closedSelmerDim, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ClosedSelmer),
    Nat.card_zmod]

/-- Unconditional cardinality form: the closed Selmer group has at least `2^28`
elements. -/
theorem closedSelmer_natCard_ge_28 : 2 ^ 28 ≤ Nat.card ClosedSelmer := by
  have h : 2 ^ 28 ≤ 2 ^ closedSelmerDim :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) closedSelmerDim_ge_28
  rwa [closedSelmer_natCard]

/-- **Conditional upper bound.**  If the concrete closed Selmer group has
`𝔽₂`-dimension at most `28`, then the Elkies curve has Mordell–Weil rank at most
`28`.  This is the *only* remaining numerical input of the assembly: the descent
step above is proved, and the lower bound is the compiled `OMA.solution`. -/
theorem rank_le_28_of_closedSelmerDim_le (h : closedSelmerDim ≤ 28) :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point ≤ 28 :=
  closedSelmer_descent.trans h

/-- **Conditional exact rank**, in the shape of the upstream target
`finrank ℤ elkies28.Point = 28`.  Combines the conditional upper bound with the
compiled lower bound `OMA.solution` (`28 ≤ finrank ℤ elkies28.Point`). -/
theorem rank_eq_28_of_closedSelmerDim_le (h : closedSelmerDim ≤ 28) :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  le_antisymm (rank_le_28_of_closedSelmerDim_le h) OMA.solution

/-- Any proof of the input is automatically tight: the compiled lower bound
forces the closed Selmer dimension itself to be exactly `28`. -/
theorem closedSelmerDim_eq_28 (h : closedSelmerDim ≤ 28) : closedSelmerDim = 28 :=
  le_antisymm h closedSelmerDim_ge_28

/-- Cardinality form of the input: `#ClosedSelmer ≤ 2^28` is equivalent to the
dimension bound, and hence also yields the exact rank. -/
theorem rank_eq_28_of_closedSelmer_natCard_le
    (h : Nat.card ClosedSelmer ≤ 2 ^ 28) :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 := by
  apply rank_eq_28_of_closedSelmerDim_le
  have h2 : 2 ^ closedSelmerDim ≤ 2 ^ 28 := by rwa [closedSelmer_natCard] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2

/-- Under the input, the closed Selmer group has cardinality exactly `2^28`. -/
theorem closedSelmer_natCard_eq_28 (h : closedSelmerDim ≤ 28) :
    Nat.card ClosedSelmer = 2 ^ 28 := by
  rw [closedSelmer_natCard, closedSelmerDim_eq_28 h]

/-! ## 2b. Certificate interfaces for the numerical input

Downstream work can discharge `closedSelmerDim ≤ 28` by exhibiting explicit
`𝔽₂`-coordinates on the Selmer group.  These lemmas turn such a certificate into
the input of §2, and hence into the exact rank. -/

/-- **Spanning certificate.**  If `v` is a finite family of closed Selmer classes
whose `𝔽₂`-span is everything, then the dimension is at most the number of
classes. -/
theorem closedSelmerDim_le_of_span {ι : Type*} [Fintype ι] (v : ι → ClosedSelmer)
    (hv : Submodule.span (ZMod 2) (Set.range v) = ⊤) :
    closedSelmerDim ≤ Fintype.card ι :=
  finrank_le_of_span_eq_top hv

/-- **28-class certificate.**  `28` explicit Selmer classes spanning `ClosedSelmer`
give the exact target `finrank ℤ E(ℚ) = 28`. -/
theorem rank_eq_28_of_span (v : Fin 28 → ClosedSelmer)
    (hv : Submodule.span (ZMod 2) (Set.range v) = ⊤) :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  rank_eq_28_of_closedSelmerDim_le
    ((closedSelmerDim_le_of_span v hv).trans (le_refl 28))

/-- **Coordinate certificate.**  A linear equivalence of `ClosedSelmer` with the
explicit coordinate space `Fin n → ZMod 2` computes the dimension exactly. -/
theorem closedSelmerDim_eq_of_linearEquiv {n : ℕ}
    (e : ClosedSelmer ≃ₗ[ZMod 2] (Fin n → ZMod 2)) : closedSelmerDim = n := by
  have h := e.finrank_eq
  simpa [closedSelmerDim] using h

/-- Exact-coordinate form of the target: `ClosedSelmer ≅ 𝔽₂^28` gives rank `28`. -/
theorem rank_eq_28_of_linearEquiv (e : ClosedSelmer ≃ₗ[ZMod 2] (Fin 28 → ZMod 2)) :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  rank_eq_28_of_closedSelmerDim_le (closedSelmerDim_eq_of_linearEquiv e).le

/-! ## 3. Brumer–Kramer-shaped data over a cubic field -/

/-- `g`, the `𝔽₂`-dimension of the `2`-torsion subgroup of the ideal class group
of `K`.  (Same definition as `OMA.Gap.classTorsionRank2` in
`checks/UpperGapInterface.lean`; it is repeated here because that file re-declares
`EllipticCurveRank.WeierstrassCurve.elkies28` and therefore cannot be imported
together with `LowerBoundLocal`.) -/
def classTorsionRank2 (K : Type*) [Field K] [NumberField K] : ℕ :=
  letI : Module (ZMod 2)
      (AddSubgroup.torsionBy (Additive (ClassGroup (NumberField.RingOfIntegers K))) 2) :=
    AddSubgroup.torsionBy.zmodModule
  Module.finrank (ZMod 2)
    (AddSubgroup.torsionBy (Additive (ClassGroup (NumberField.RingOfIntegers K))) 2)

/-- The Brumer–Kramer-shaped upper-bound data, *with the Selmer side pinned to the
concrete closed Selmer group of the Elkies normal form* (rather than an abstract
`Sel`).  Fields:

* `K` — a cubic number field (in the intended application, `K28`, the cubic
  subfield of `ℚ(E[2])`);
* `dim_le_class_add_eight` — the Brumer–Kramer/KSW inequality
  `dim Sel₂ ≤ g + u + n = g + 8` (`u = 2` since `Δ > 0`, `n = 6`), transported to
  `ClosedSelmer` — this transport is *not* proved here and is the remaining
  identification gap;
* `class_le_twenty` — `g ≤ 20`, the output of the relation-matrix / generation
  argument.

Note that `descent_le` of `UpperGapInterface.KSWUpperData` is no longer a field:
it is the proved theorem `closedSelmer_descent`. -/
structure ClosedSelmerClassData where
  /-- the cubic field `K28` -/
  K : Type*
  [fieldK : Field K]
  [numberFieldK : NumberField K]
  /-- `[K : ℚ] = 3` -/
  cubic : Module.finrank ℚ K = 3
  /-- `dim ClosedSelmer ≤ g + 8` -/
  dim_le_class_add_eight : closedSelmerDim ≤ classTorsionRank2 K + 8
  /-- `g ≤ 20` -/
  class_le_twenty : classTorsionRank2 K ≤ 20

attribute [instance] ClosedSelmerClassData.fieldK ClosedSelmerClassData.numberFieldK

namespace ClosedSelmerClassData

theorem dim_le_28 (D : ClosedSelmerClassData) : closedSelmerDim ≤ 28 := by
  have h1 := D.dim_le_class_add_eight
  have h2 := D.class_le_twenty
  omega

theorem rank_le (D : ClosedSelmerClassData) :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point ≤ 28 :=
  rank_le_28_of_closedSelmerDim_le D.dim_le_28

/-- The exact target shape, from the Brumer–Kramer-shaped data. -/
theorem rank_eq (D : ClosedSelmerClassData) :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  rank_eq_28_of_closedSelmerDim_le D.dim_le_28

/-- Tightness: the data force `g = 20`.  In particular `class_le_twenty` cannot be
weakened to `g ≤ 19` without contradicting the compiled lower bound. -/
theorem classTorsionRank2_eq_twenty (D : ClosedSelmerClassData) :
    classTorsionRank2 D.K = 20 := by
  have h1 := D.dim_le_class_add_eight
  have h2 := D.class_le_twenty
  have h3 := D.dim_le_28
  have h4 : closedSelmerDim = 28 := closedSelmerDim_eq_28 h3
  omega

/-- Tightness: the data force `dim ClosedSelmer = 28`. -/
theorem closedSelmerDim_eq_twentyeight (D : ClosedSelmerClassData) :
    closedSelmerDim = 28 :=
  closedSelmerDim_eq_28 D.dim_le_28

end ClosedSelmerClassData

universe u

/-- **The abstract `Sel₂` interface, in the `LowerBoundLocal` environment.**

`checks/UpperGapInterface.lean` states the same interface, but its copy of
`EllipticCurveRank.WeierstrassCurve.elkies28` makes it impossible to import
together with `LowerBoundLocal` (Lean: `environment already contains
'EllipticCurveRank.WeierstrassCurve.elkies28'`).  This is the merged version, so
that a future formalization of the genuine `2`-Selmer group can instantiate it
directly.

The intended instantiation is `Sel := Sel₂(E/ℚ)` as defined by local Kummer
images at *all* places (KSW arXiv:1606.07178, §3).  For that object
`descent` is the exact sequence `0 → E(ℚ)/2E(ℚ) → Sel₂ → Sha[2] → 0` together with
`E(ℚ)[2] = 0`, and `bk` is Brumer–Kramer Prop. 7.1 as restated by KSW Prop. 3.1.
Neither is proved here. -/
structure SelmerBoundData where
  /-- the cubic field `K28` -/
  K : Type u
  [fieldK : Field K]
  [numberFieldK : NumberField K]
  /-- the `2`-Selmer `𝔽₂`-vector space of `E/ℚ` (or any upper approximation of it) -/
  Sel : Type u
  [addSel : AddCommGroup Sel]
  [modSel : Module (ZMod 2) Sel]
  /-- `[K : ℚ] = 3` -/
  cubic : Module.finrank ℚ K = 3
  /-- `rank E(ℚ) ≤ dim Sel` -/
  descent : Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point ≤
    Module.finrank (ZMod 2) Sel
  /-- Brumer–Kramer / KSW: `dim Sel₂ ≤ g + u + n = g + 8` -/
  bk : Module.finrank (ZMod 2) Sel ≤ classTorsionRank2 K + 8
  /-- `g ≤ 20` -/
  class_le_twenty : classTorsionRank2 K ≤ 20

attribute [instance] SelmerBoundData.fieldK SelmerBoundData.numberFieldK
  SelmerBoundData.addSel SelmerBoundData.modSel

namespace SelmerBoundData

theorem rank_le (D : SelmerBoundData) :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point ≤ 28 := by
  have h1 := D.descent
  have h2 := D.bk
  have h3 := D.class_le_twenty
  omega

/-- The exact target shape `finrank ℤ elkies28.Point = 28` from the abstract data. -/
theorem rank_eq (D : SelmerBoundData) :
    Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  le_antisymm D.rank_le OMA.solution

/-- Tightness: the data force `g = 20`, so the class bound cannot be weakened. -/
theorem classTorsionRank2_eq_twenty (D : SelmerBoundData) :
    classTorsionRank2 D.K = 20 := by
  have h1 := D.descent
  have h2 := D.bk
  have h3 := D.class_le_twenty
  have h4 : Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
    D.rank_eq
  omega

end SelmerBoundData

end

end ElkiesDescent

/-! ## 4. The target shape in the `OMA` namespace

The two theorems below have exactly the type of the upstream statement
`EllipticCurveRank.WeierstrassCurve.rank_elkies28` (pinned commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`), with a named conditional input.
They are *not* a proof of that statement: the input `h` (respectively the data `D`)
is the remaining mathematical content. -/

namespace OMA

open EllipticCurveRank

theorem rank_elkies28_of_closedSelmerDim
    (h : ElkiesDescent.closedSelmerDim ≤ 28) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  ElkiesDescent.rank_eq_28_of_closedSelmerDim_le h

theorem rank_elkies28_of_classData (D : ElkiesDescent.ClosedSelmerClassData) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  D.rank_eq

theorem rank_elkies28_of_selmerData (D : ElkiesDescent.SelmerBoundData) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  D.rank_eq

end OMA

#print axioms ElkiesDescent.closedSelmerModule
#print axioms ElkiesDescent.closedSelmerFinite
#print axioms ElkiesDescent.closedSelmer_descent
#print axioms ElkiesDescent.closedSelmerDim_ge_28
#print axioms ElkiesDescent.closedSelmer_natCard_ge_28
#print axioms ElkiesDescent.rank_le_28_of_closedSelmerDim_le
#print axioms ElkiesDescent.rank_eq_28_of_closedSelmerDim_le
#print axioms ElkiesDescent.closedSelmerDim_eq_28
#print axioms ElkiesDescent.closedSelmer_natCard
#print axioms ElkiesDescent.rank_eq_28_of_closedSelmer_natCard_le
#print axioms ElkiesDescent.closedSelmer_natCard_eq_28
#print axioms ElkiesDescent.closedSelmerDim_le_of_span
#print axioms ElkiesDescent.rank_eq_28_of_span
#print axioms ElkiesDescent.closedSelmerDim_eq_of_linearEquiv
#print axioms ElkiesDescent.rank_eq_28_of_linearEquiv
#print axioms ElkiesDescent.ClosedSelmerClassData.dim_le_28
#print axioms ElkiesDescent.ClosedSelmerClassData.rank_le
#print axioms ElkiesDescent.ClosedSelmerClassData.rank_eq
#print axioms ElkiesDescent.ClosedSelmerClassData.classTorsionRank2_eq_twenty
#print axioms ElkiesDescent.ClosedSelmerClassData.closedSelmerDim_eq_twentyeight
#print axioms OMA.rank_elkies28_of_closedSelmerDim
#print axioms ElkiesDescent.SelmerBoundData.rank_le
#print axioms ElkiesDescent.SelmerBoundData.rank_eq
#print axioms ElkiesDescent.SelmerBoundData.classTorsionRank2_eq_twenty
#print axioms OMA.rank_elkies28_of_classData
#print axioms OMA.rank_elkies28_of_selmerData
