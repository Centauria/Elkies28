/-
# Elkies28, direction (A): parity / second-descent arithmetic, self-contained draft

DROP-IN candidate, self-contained: `import Mathlib` only (no other module, no
olean needed).  Machine-checked with Lean 4.33.1 and the installed Mathlib; every
named result reports `#print axioms` = `[propext, Classical.choice, Quot.sound]`
(the two arithmetic sections use only `propext` and `Quot.sound`).  No `sorry`, no
`axiom`, no `native_decide`, no `opaque`, and no use of the upstream `mordell_weil`
`sorry`.

**This is not a proof of `finrank ℤ elkies28.Point = 28`.**  It is the parity /
second-descent arithmetic reduction, with every arithmetic-geometry input named as
an explicit hypothesis:

* `28 ≤ r` — the published 28 independent points (audited elsewhere);
* `r ≤ w` — Kummer functoriality (`r ≤ dim im(Sel₄ → Sel₂)`), trivial torsion;
* `finrank V ≤ g + 8` — Brumer--Kramer for this curve (`u = 2`, `#Φ_m = 4`,
  `3` split in `K28`);
* `Even (finrank V)` — Dokchitser--Dokchitser 2-Selmer parity, root number `+1`;
* `W = LinearMap.ker B` — Shukla--Stoll §1: `im(Sel₄ → Sel₂)` is the radical of
  the pulled-back Cassels--Tate pairing (this is what makes `c` even; that step is
  *proved* below, not assumed);
* `g ≤ 21`, `g ≤ 23`, `g ≤ 25` — class-group / 2-class-rank bounds, **not known**.

Sections, in file order: (1) `Elkies28Parity` — the `ℕ`-arithmetic; (2)
`Elkies28SelmerPairing` — nondegenerate alternating ⇒ even dimension, and
`Even c`; (3) `Elkies28Criterion` — the assembled criteria.
-/
import Mathlib
/-
# Direction (A): the parity / second-descent arithmetic for `elkies28`

This file formalises *only* the elementary `ℕ`-arithmetic that every
"rank = 28 from parity plus a class-group/2-Selmer bound" argument uses.
Nothing here proves or assumes anything about `elkies28` itself, and
`finrank ℤ elkies28.Point = 28` is **not** claimed.

## The arithmetic-geometry inputs, and their status

The variables and the hypotheses that carry mathematical content are:

* `r` — the Mordell–Weil rank of `E = elkies28` over `ℚ` (`r = finrank ℤ E(ℚ)`).
  Input `28 ≤ r`: the published 28 independent points (audited separately in
  `research/elkies28-rank/checks/LowerBoundLocal.lean` and
  `F2Independence.sage`).  **Proved upstream of this file, not here.**
* `v` — `v = dim_{𝔽₂} Sel₂(E/ℚ)`.
  Input `Even v`: Dokchitser–Dokchitser, *On the BSD quotients modulo squares*
  (Annals 172 (2010), Thm 1.4), gives `corank_{ℤ₂} Sel_{2^∞} = w(E)`; with the
  exact root number `w(E) = +1` (computed unconditionally by multiplying local
  root numbers over the complete bad-prime support, see
  `.ultramath/smx2y90cx/m7/results/report.md` §2) and the Cassels–Tate
  argument of that report, `v` is even.  **Not formalised here.**
* `w` — `w = dim_{𝔽₂} im(Sel₄(E/ℚ) → Sel₂(E/ℚ))`.
  Input `r ≤ w`: from the Kummer commutative diagram (Shukla–Stoll,
  arXiv:2302.01640, §1) plus trivial rational torsion.  **Not formalised here.**
* `g` — `g = dim_{𝔽₂} Cl(K28)[2]` for the cubic field `K28`.
  Inputs `g ≤ 21`, `g ≤ 23`, `g ≤ 25`: class-group computations.
  **Not formalised here and, at present, not known for `elkies28`.**
* `c` — `c = v - w` (written additively as `v = w + c` to avoid truncated
  subtraction).  Input `Even c`: the Cassels–Tate pairing on `Sel₂` is
  alternating with `W = im(Sel₄ → Sel₂)` equal to its own orthogonal
  complement, so it induces a **nondegenerate alternating** `𝔽₂`-form on
  `V/W`, whose dimension `c` is therefore even.  The formal content of that
  step ("nondegenerate alternating `𝔽₂`-space has even dimension") is checked
  in `Symplectic.lean`; the arithmetic-geometry hypothesis `W = W^⊥` is an
  explicit input there and is **not** proved.
* `v ≤ g + 8` — Brumer–Kramer for `E` with `u = 2`, `#Φ_m = 4` and the
  additive prime `3` split in `K28` (KSW arXiv:1606.07178, Prop. 3.1 and the
  computation following it).  **Not formalised here.**

Each `theorem` below is therefore a *conditional* reduction: it says precisely
which inputs a future proof of the arithmetic-geometry statements would have to
supply.  There are no `sorry`s, no axioms, no `native_decide`, no `opaque`, and
no use of the upstream `mordell_weil` `sorry`.
-/

namespace Elkies28Parity

/-! ## Two elementary `ℕ` parity lemmas -/

/-- An even natural number is twice its half.  Stated in this direction so that
the right-hand side can be compared with `2 * (n / 2)` for a larger `n`. -/
lemma two_mul_div_two_of_even {v : ℕ} (hv : Even v) : 2 * (v / 2) = v := by
  have h : v / 2 * 2 = v := Nat.div_mul_cancel (even_iff_two_dvd.mp hv)
  rw [mul_comm] at h
  exact h

/-- An even number bounded by `n` is bounded by twice `n`'s half: this is the
only place where `⌊·/2⌋` enters, and truncation is harmless because the term
being halved is even. -/
lemma even_le_two_mul_div_two {v n : ℕ} (hv : Even v) (h : v ≤ n) :
    v ≤ 2 * (n / 2) :=
  calc v = 2 * (v / 2) := (two_mul_div_two_of_even hv).symm
    _ ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 (Nat.div_le_div_right h)

/-- A nonzero even natural number is at least `2`.  This is the way the
nonvanishing of a Cassels–Tate pairing value is consumed. -/
lemma two_le_of_even_of_ne_zero {c : ℕ} (hc : Even c) (h : c ≠ 0) : 2 ≤ c := by
  obtain ⟨k, hk⟩ := hc
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · exact absurd (by omega) h
  · omega

/-! ## The truncation-free form of the bound

The report's inequality `r ≤ 2*⌊(g+8)/2⌋ - c` is stated additively, so that no
truncated subtraction appears anywhere in the formalisation. -/

/-- **The quantitative bound.** If `r ≤ w`, `v = w + c`, `v ≤ g + 8` and `v` is
even, then `r + c ≤ 2 * ⌊(g+8)/2⌋`.  This is the exact `ℕ`-form of
`r ≤ 2*⌊(g+8)/2⌋ - c`. -/
theorem rank_add_c_le {r v w g c : ℕ} (h_rw : r ≤ w) (h_v : v = w + c)
    (h_vg : v ≤ g + 8) (h_v_even : Even v) :
    r + c ≤ 2 * ((g + 8) / 2) := by
  have h := even_le_two_mul_div_two h_v_even h_vg
  omega

/-! ## The main implication -/

/-- **The core reduction.** The hypotheses are exactly those listed in the
module docstring; `h_gap` is the Cassels–Tate (or "$g$ small enough") input.
Note that `Even c` is *not* needed for this implication: the bound
`c ≥ 2*⌊(g+8)/2⌋ - 28` already has the parity of `v` baked into it.  `Even c`
is used below only to upgrade `c ≠ 0` to `2 ≤ c`. -/
theorem rank_eq_twenty_eight_of_parity
    (r v w g c : ℕ) (h_lower : 28 ≤ r) (h_rw : r ≤ w) (h_v : v = w + c)
    (h_vg : v ≤ g + 8) (h_v_even : Even v) (_h_c_even : Even c)
    (h_gap : 2 * ((g + 8) / 2) ≤ 28 + c) : r = 28 := by
  have h := rank_add_c_le h_rw h_v h_vg h_v_even
  omega

/-- **`g ≤ 21` suffices, with no second-descent input at all.** -/
theorem rank_eq_twenty_eight_of_g_le_twenty_one
    (r v w g c : ℕ) (h_lower : 28 ≤ r) (h_rw : r ≤ w) (h_v : v = w + c)
    (h_vg : v ≤ g + 8) (h_v_even : Even v) (h_g : g ≤ 21) : r = 28 := by
  have hbound := rank_add_c_le h_rw h_v h_vg h_v_even
  have hg : (g + 8) / 2 ≤ 14 := by
    have h29 : g + 8 ≤ 29 := by omega
    simpa using Nat.div_le_div_right (c := 2) h29
  have : 2 * ((g + 8) / 2) ≤ 28 := by omega
  omega

/-- **`g ≤ 23` plus one nonzero Cassels–Tate value.**  A single certified
nonzero pairing between two actual `2`-Selmer classes gives `c ≠ 0`; since `c`
is even this is `2 ≤ c`. -/
theorem rank_eq_twenty_eight_of_g_le_twenty_three_of_nonzero_pairing
    (r v w g c : ℕ) (h_lower : 28 ≤ r) (h_rw : r ≤ w) (h_v : v = w + c)
    (h_vg : v ≤ g + 8) (h_v_even : Even v) (h_c_even : Even c) (h_g : g ≤ 23)
    (h_c_ne : c ≠ 0) : r = 28 := by
  have hc : 2 ≤ c := two_le_of_even_of_ne_zero h_c_even h_c_ne
  have hg : (g + 8) / 2 ≤ 15 := by
    have h31 : g + 8 ≤ 31 := by omega
    simpa using Nat.div_le_div_right (c := 2) h31
  have hgap : 2 * ((g + 8) / 2) ≤ 28 + c := by omega
  exact rank_eq_twenty_eight_of_parity r v w g c h_lower h_rw h_v h_vg h_v_even h_c_even hgap

/-- The same statement in the form "pairing codimension `c ≥ 2`". -/
theorem rank_eq_twenty_eight_of_g_le_twenty_three_of_codim
    (r v w g c : ℕ) (h_lower : 28 ≤ r) (h_rw : r ≤ w) (h_v : v = w + c)
    (h_vg : v ≤ g + 8) (h_v_even : Even v) (h_c_even : Even c) (h_g : g ≤ 23)
    (h_c : 2 ≤ c) : r = 28 := by
  have hg : (g + 8) / 2 ≤ 15 := by
    have h31 : g + 8 ≤ 31 := by omega
    simpa using Nat.div_le_div_right (c := 2) h31
  have hgap : 2 * ((g + 8) / 2) ≤ 28 + c := by omega
  exact rank_eq_twenty_eight_of_parity r v w g c h_lower h_rw h_v h_vg h_v_even h_c_even hgap

/-- **`g ≤ 25` plus pairing codimension `c ≥ 4`.**  Four dimensions of
second-descent cancellation buy two more units of `g`. -/
theorem rank_eq_twenty_eight_of_g_le_twenty_five_of_codim
    (r v w g c : ℕ) (h_lower : 28 ≤ r) (h_rw : r ≤ w) (h_v : v = w + c)
    (h_vg : v ≤ g + 8) (h_v_even : Even v) (h_c_even : Even c) (h_g : g ≤ 25)
    (h_c : 4 ≤ c) : r = 28 := by
  have hg : (g + 8) / 2 ≤ 16 := by
    have h33 : g + 8 ≤ 33 := by omega
    simpa using Nat.div_le_div_right (c := 2) h33
  have hgap : 2 * ((g + 8) / 2) ≤ 28 + c := by omega
  exact rank_eq_twenty_eight_of_parity r v w g c h_lower h_rw h_v h_vg h_v_even h_c_even hgap

/-- **The general sufficient condition**, in the truncation-free form
`2*⌊(g-20)/2⌋ ≤ c` (the hypothesis `20 ≤ g` is what makes `g - 20` honest). -/
theorem rank_eq_twenty_eight_of_pairing_gap
    (r v w g c : ℕ) (h_g_large : 20 ≤ g) (h_lower : 28 ≤ r) (h_rw : r ≤ w)
    (h_v : v = w + c) (h_vg : v ≤ g + 8) (h_v_even : Even v) (_h_c_even : Even c)
    (h_gap : 2 * ((g - 20) / 2) ≤ c) : r = 28 := by
  have hbound := rank_add_c_le h_rw h_v h_vg h_v_even
  -- `(g + 8) / 2 = (g - 20) / 2 + 14` because `g + 8 = (g - 20) + 28`.
  have hsplit : (g + 8) / 2 = (g - 20) / 2 + 14 := by
    omega
  omega

#print axioms two_mul_div_two_of_even
#print axioms even_le_two_mul_div_two
#print axioms two_le_of_even_of_ne_zero
#print axioms rank_add_c_le
#print axioms rank_eq_twenty_eight_of_parity
#print axioms rank_eq_twenty_eight_of_g_le_twenty_one
#print axioms rank_eq_twenty_eight_of_g_le_twenty_three_of_nonzero_pairing
#print axioms rank_eq_twenty_eight_of_g_le_twenty_three_of_codim
#print axioms rank_eq_twenty_eight_of_g_le_twenty_five_of_codim
#print axioms rank_eq_twenty_eight_of_pairing_gap

/-! ## Non-vacuity of the hypothesis bundles

A conditional theorem whose hypotheses cannot hold together proves nothing.  These
two statements check that the numerical hypotheses of the `g ≤ 21` and the
`g ≤ 23` + nonzero-pairing criteria are *simultaneously satisfiable*, and that the
criteria then really conclude `r = 28`.  They say nothing about `elkies28`: the
witnesses are abstract natural numbers standing in for `(rank, v, w, g, c)`, and the
arithmetic-geometry inputs remain unproved. -/

/-- The `g ≤ 21` hypothesis bundle is satisfiable (`v = w = 28`, `c = 0`, `g = 21`). -/
theorem hypotheses_g_le_twenty_one_consistent :
    ∃ r v w g c : ℕ, 28 ≤ r ∧ r ≤ w ∧ v = w + c ∧ v ≤ g + 8 ∧ Even v ∧ Even c ∧
      g ≤ 21 ∧ r = 28 := by
  refine ⟨28, 28, 28, 21, 0, by omega, by omega, by omega, by omega, ?_, ⟨0, rfl⟩, by omega,
    rfl⟩
  exact ⟨14, rfl⟩

/-- The `g ≤ 23` + nonzero-pairing hypothesis bundle is satisfiable
(`v = 30`, `w = 28`, `c = 2`, `g = 23`). -/
theorem hypotheses_g_le_twenty_three_consistent :
    ∃ r v w g c : ℕ, 28 ≤ r ∧ r ≤ w ∧ v = w + c ∧ v ≤ g + 8 ∧ Even v ∧ Even c ∧
      g ≤ 23 ∧ c ≠ 0 ∧ r = 28 := by
  refine ⟨28, 30, 28, 23, 2, by omega, by omega, by omega, by omega, ?_, ⟨1, rfl⟩, by omega,
    by omega, rfl⟩
  exact ⟨15, rfl⟩

#print axioms hypotheses_g_le_twenty_one_consistent
#print axioms hypotheses_g_le_twenty_three_consistent

end Elkies28Parity

/-
# Direction (A): the abstract Cassels--Tate parity step

The parity input `c` even used by `DescentParity.lean` is *not* arithmetic: it is
the statement that a finite-dimensional `𝔽₂`-space carrying a **nondegenerate
alternating** bilinear form has **even dimension**.  That is what the
Cassels--Tate pairing gives on `Sel₂(E)/im(Sel₄(E) → Sel₂(E))`
(Shukla--Stoll, arXiv:2302.01640, §1: `im(Sel₄ → Sel₂)` is the common left and
right kernel, i.e. the radical, of the pulled-back pairing).

This file proves:

* `exists_pairing_eq_one` — in a nondegenerate alternating space a nonzero vector
  has a partner with pairing value exactly `1`;
* `exists_hyperbolic_decomposition` — such a pair spans a hyperbolic plane `P`
  with `Disjoint P P^⊥`; the perpendicular complement is again nondegenerate
  alternating and `finrank V = finrank P^⊥ + 2`;
* `even_finrank_of_isAlt_nondegenerate` — **a nondegenerate alternating form on a
  finite-dimensional vector space forces the dimension to be even** (induction on
  the dimension along the hyperbolic decomposition);
* `even_finrank_gap_of_radical` — if `B` is alternating with radical
  `W = LinearMap.ker B` (for an alternating form the left kernel is also the right
  kernel), then `finrank V - finrank W` is even.  This is exactly the shape of the
  hypothesis `Even c` consumed by `DescentParity.lean`.

Everything is unconditional algebra over an arbitrary field; nothing here says
anything about `elkies28`.  In particular the arithmetic-geometry statement
"`im(Sel₄ → Sel₂)` is the radical of the Cassels--Tate pairing on `Sel₂`" is an
**input**, recorded as the hypothesis `hW` below, and is *not* proved here.
There are no `sorry`s, no axioms and no `native_decide`.
-/

namespace Elkies28SelmerPairing

open LinearMap (BilinForm)
open Module

universe u v

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- **A hyperbolic partner.**  In a nondegenerate alternating space over a field,
every nonzero vector is paired to `1` against some vector. -/
theorem exists_pairing_eq_one {B : BilinForm K V} (hnd : B.Nondegenerate) {v : V} (hv : v ≠ 0) :
    ∃ w : V, B v w = 1 := by
  have hne : ¬ ∀ y, B v y = 0 := fun h => hv (hnd.1 v h)
  rw [not_forall] at hne
  obtain ⟨y, hy⟩ := hne
  refine ⟨(B v y)⁻¹ • y, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]

/-- **Hyperbolic decomposition of a nondegenerate alternating space.**  A nonzero
vector and its `1`-partner span a plane `P` disjoint from its own orthogonal
complement, so `V = P ⊕ P^⊥`, the complement inherits a nondegenerate alternating
form, and `finrank V = finrank P^⊥ + 2`. -/
theorem exists_hyperbolic_decomposition {B : BilinForm K V} (hnd : B.Nondegenerate)
    (halt : B.IsAlt) (hpos : 0 < finrank K V) :
    ∃ P : Submodule K V, finrank K P = 2 ∧ Disjoint P (B.orthogonal P) ∧
      (B.restrict (B.orthogonal P)).IsAlt ∧
      (B.restrict (B.orthogonal P)).Nondegenerate ∧
      finrank K V = finrank K (B.orthogonal P) + 2 := by
  classical
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  obtain ⟨w, hvw⟩ := exists_pairing_eq_one hnd hv
  have hw_ne : w ≠ 0 := by rintro rfl; rw [map_zero] at hvw; exact zero_ne_one hvw
  have hwv : B w v = -1 := by
    have h := halt.neg_eq v w
    rw [hvw] at h
    exact h.symm
  have hvv : B v v = 0 := halt.self_eq_zero v
  have hww : B w w = 0 := halt.self_eq_zero w
  have hw_not_mem : w ∉ (K ∙ v : Submodule K V) := by
    intro hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    rw [← ha, map_smul, smul_eq_mul, hvv, mul_zero] at hvw
    exact one_ne_zero hvw.symm
  have hinf : (K ∙ v : Submodule K V) ⊓ (K ∙ w : Submodule K V) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxv, hxw⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxv
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxw
    rcases eq_or_ne b 0 with hb0 | hb0
    · rw [hb0, zero_smul] at hb
      rw [← hb]
      exact Submodule.zero_mem _
    · exfalso
      apply hw_not_mem
      have hbw : b • w = a • v := hb
      have : w = (b⁻¹ * a) • v := by
        calc w = b⁻¹ • (b • w) := by rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
          _ = b⁻¹ • (a • v) := by rw [hbw]
          _ = (b⁻¹ * a) • v := by rw [smul_smul]
      rw [this]
      exact Submodule.smul_mem (K ∙ v) (b⁻¹ * a) (Submodule.subset_span (Set.mem_singleton v))
  have hv1 : finrank K (K ∙ v : Submodule K V) = 1 := finrank_span_singleton hv
  have hw1 : finrank K (K ∙ w : Submodule K V) = 1 := finrank_span_singleton hw_ne
  have hP2 : finrank K (K ∙ v ⊔ K ∙ w : Submodule K V) = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (s := (K ∙ v : Submodule K V))
      (t := (K ∙ w : Submodule K V))
    rw [hinf, hv1, hw1, finrank_bot] at h
    omega
  have hdisj : Disjoint (K ∙ v ⊔ K ∙ w : Submodule K V)
      (B.orthogonal (K ∙ v ⊔ K ∙ w : Submodule K V)) := by
    rw [Submodule.disjoint_def]
    intro x hxP hxO
    obtain ⟨y, hyP, z, hzP, rfl⟩ := Submodule.mem_sup.mp hxP
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hyP
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hzP
    have h1 : B w (a • v + b • w) = 0 :=
      (BilinForm.mem_orthogonal_iff.mp hxO) w
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton w)))
    have h2 : B v (a • v + b • w) = 0 :=
      (BilinForm.mem_orthogonal_iff.mp hxO) v
        (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton v)))
    have ha : a = 0 := by
      have h := h1
      rw [map_add, map_smul, map_smul, hwv, hww, smul_eq_mul, smul_eq_mul, mul_neg_one,
        mul_zero, add_zero] at h
      exact neg_eq_zero.mp h
    have hb : b = 0 := by
      have h := h2
      rw [map_add, map_smul, map_smul, hvv, hvw, smul_eq_mul, smul_eq_mul, mul_zero, mul_one,
        zero_add] at h
      exact h
    rw [ha, hb, zero_smul, zero_smul, add_zero]
  refine ⟨(K ∙ v : Submodule K V) ⊔ (K ∙ w : Submodule K V), hP2, hdisj, fun x => halt x.1,
    ?_, ?_⟩
  · refine B.nondegenerate_restrict_of_disjoint_orthogonal halt.isRefl ?_
    rw [B.orthogonal_orthogonal hnd halt.isRefl]
    exact hdisj.symm
  · have hcompl : IsCompl (K ∙ v ⊔ K ∙ w : Submodule K V)
        (B.orthogonal (K ∙ v ⊔ K ∙ w : Submodule K V)) :=
      (B.isCompl_orthogonal_iff_disjoint halt.isRefl).mpr hdisj
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (s := (K ∙ v ⊔ K ∙ w : Submodule K V))
      (t := B.orthogonal (K ∙ v ⊔ K ∙ w : Submodule K V))
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, hP2] at h
    omega

/-- The induction principle behind `even_finrank_of_isAlt_nondegenerate`, stated with
the dimension as an explicit parameter so that strong induction applies. -/
theorem even_finrank_aux (n : ℕ) :
    ∀ (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (B : BilinForm K V), finrank K V = n → B.IsAlt → B.Nondegenerate → Even n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ B hn halt hnd
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]
      exact ⟨0, rfl⟩
    · obtain ⟨P, hP2, hdisj, halt', hnd', hdim⟩ :=
        exists_hyperbolic_decomposition (B := B) hnd halt (by omega)
      have hlt : finrank K (B.orthogonal P) < n := by omega
      have hrec : Even (finrank K (B.orthogonal P)) :=
        ih (finrank K (B.orthogonal P)) hlt (V := ↥(B.orthogonal P))
          (B := B.restrict (B.orthogonal P)) rfl halt' hnd'
      obtain ⟨k, hk⟩ := hrec
      exact ⟨k + 1, by omega⟩

/-- **A nondegenerate alternating form forces even dimension.** -/
theorem even_finrank_of_isAlt_nondegenerate {B : BilinForm K V} (halt : B.IsAlt)
    (hnd : B.Nondegenerate) : Even (finrank K V) :=
  even_finrank_aux (K := K) (finrank K V) V B rfl halt hnd

/-- **`Even c`.**  Let `B` be an alternating form on a finite-dimensional space and
suppose `W` is its radical, `W = LinearMap.ker B`.  Then `finrank V - finrank W`
(the dimension of the induced nondegenerate alternating form on `V/W`) is even.

This is the precise formal content of "the Cassels--Tate pairing makes
`c = v - w` even".  The identification of `W` with `im(Sel₄ → Sel₂)` is the
arithmetic-geometry input, not proved here. -/
theorem even_finrank_gap_of_radical {B : BilinForm K V} (halt : B.IsAlt) {W : Submodule K V}
    (hW : W = LinearMap.ker B) : Even (finrank K V - finrank K W) := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  -- the radical is annihilated on the right as well
  have hright : ∀ (x w : V), w ∈ W → B x w = 0 := by
    intro x w hw
    have hwker : B w = 0 := LinearMap.mem_ker.mp (hW ▸ hw)
    have hzero : B w x = 0 := by rw [hwker]; rfl
    exact (halt.eq_iff (x := x) (y := w)).mpr hzero
  -- a complement of the radical is nondegenerate
  have hdisj : Disjoint C (B.orthogonal C) := by
    rw [Submodule.disjoint_def]
    intro x hxC hxO
    have hxker : x ∈ LinearMap.ker B := by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun y => ?_
      have hy' : y ∈ W ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨w, hwW, c, hcC, hy⟩ := Submodule.mem_sup.mp hy'
      rw [← hy, map_add, hright x w hwW, zero_add]
      exact (halt.eq_iff (x := c) (y := x)).mp ((BilinForm.mem_orthogonal_iff.mp hxO) c hcC)
    rw [← hW] at hxker
    have hxbot : x ∈ (⊥ : Submodule K V) := by
      have hxinf : x ∈ W ⊓ C := ⟨hxker, hxC⟩
      rwa [hC.inf_eq_bot] at hxinf
    exact hxbot
  have hndC : (B.restrict C).Nondegenerate :=
    B.nondegenerate_restrict_of_disjoint_orthogonal halt.isRefl hdisj
  have haltC : (B.restrict C).IsAlt := fun x => halt x.1
  have heven : Even (finrank K C) := even_finrank_of_isAlt_nondegenerate haltC hndC
  have hdim : finrank K V - finrank K W = finrank K C := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (s := W) (t := C)
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot] at h
    omega
  rwa [hdim]

#print axioms exists_pairing_eq_one
#print axioms exists_hyperbolic_decomposition
#print axioms even_finrank_aux
#print axioms even_finrank_of_isAlt_nondegenerate
#print axioms even_finrank_gap_of_radical

end Elkies28SelmerPairing

/-
# Direction (A): assembled criterion — pairing data in, `r = 28` out

This is the small index that shows how the pieces fit:

* `Symplectic.lean` proves, unconditionally, that a nondegenerate alternating
  form forces even dimension, and hence that an alternating form with radical
  `W` gives `Even (finrank V - finrank W)`.
* `DescentParity.lean` proves the arithmetic: given `28 ≤ r`, `r ≤ w`,
  `v = w + c`, `v ≤ g + 8`, `Even v`, `Even c` and `g ≤ 23` (or `g ≤ 21`),
  one gets `r = 28`.

Here the Selmer group is an abstract finite-dimensional `𝔽₂`-space with an
alternating form whose radical is the image of the `4`-descent map.  This file
supplies *no* arithmetic geometry: the four remaining inputs are named
explicitly in each statement,

* `28 ≤ r` — the published independent points (audited separately);
* `r ≤ finrank W` — Kummer functoriality plus trivial rational torsion;
* `finrank V ≤ g + 8` — Brumer–Kramer (`u = 2`, `#Φ_m = 4`, `3` split in `K28`);
* `Even (finrank V)` — Dokchitser–Dokchitser 2-Selmer parity with root number
  `+1`.

The identification `W = im(Sel₄ → Sel₂)` and `W = LinearMap.ker B`
(Shukla–Stoll §1) is the hypothesis `hrad`.  Nothing here proves
`finrank ℤ elkies28.Point = 28`, and no upstream `sorry` is used.
-/

namespace Elkies28Criterion

open Module

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

/-- **`Even c` from the Cassels–Tate pairing.**  This is `c` even, where
`c = v - w = finrank V - finrank W`. -/
theorem even_selmer_codim (B : LinearMap.BilinForm (ZMod 2) V) (W : Submodule (ZMod 2) V)
    (halt : B.IsAlt) (hrad : W = LinearMap.ker B) :
    Even (finrank (ZMod 2) V - finrank (ZMod 2) W) :=
  Elkies28SelmerPairing.even_finrank_gap_of_radical halt hrad

/-- **A single nonzero pairing value gives `c ≥ 2`.**  `hne` is the formal
shadow of "the pairing does not vanish identically on `V/W`". -/
theorem two_le_selmer_codim (B : LinearMap.BilinForm (ZMod 2) V) (W : Submodule (ZMod 2) V)
    (halt : B.IsAlt) (hrad : W = LinearMap.ker B)
    (hne : finrank (ZMod 2) V - finrank (ZMod 2) W ≠ 0) :
    2 ≤ finrank (ZMod 2) V - finrank (ZMod 2) W :=
  Elkies28Parity.two_le_of_even_of_ne_zero (even_selmer_codim B W halt hrad) hne

/-- `v = w + c` for `v = finrank V`, `w = finrank W`, `c = v - w`; the additive
form avoids any truncated subtraction in the hypotheses. -/
theorem finrank_eq_finrank_add_gap (W : Submodule (ZMod 2) V) :
    finrank (ZMod 2) V = finrank (ZMod 2) W + (finrank (ZMod 2) V - finrank (ZMod 2) W) := by
  have h : finrank (ZMod 2) W ≤ finrank (ZMod 2) V := by
    simpa using Submodule.finrank_mono (R := ZMod 2) (M := V) (s := W) (t := ⊤) le_top
  exact (Nat.add_sub_of_le h).symm

/-- **The `g ≤ 23` criterion, assembled.**  With `g ≤ 23` a single nonzero
Cassels–Tate pairing value suffices for `r = 28`. -/
theorem rank_eq_twenty_eight_of_g_le_twenty_three
    (B : LinearMap.BilinForm (ZMod 2) V) (W : Submodule (ZMod 2) V)
    (halt : B.IsAlt) (hrad : W = LinearMap.ker B)
    (r g : ℕ) (h_lower : 28 ≤ r) (h_rw : r ≤ finrank (ZMod 2) W)
    (h_vg : finrank (ZMod 2) V ≤ g + 8) (h_v_even : Even (finrank (ZMod 2) V))
    (h_g : g ≤ 23) (h_ne : finrank (ZMod 2) V - finrank (ZMod 2) W ≠ 0) : r = 28 :=
  Elkies28Parity.rank_eq_twenty_eight_of_g_le_twenty_three_of_nonzero_pairing
    r (finrank (ZMod 2) V) (finrank (ZMod 2) W) g
    (finrank (ZMod 2) V - finrank (ZMod 2) W) h_lower h_rw
    (finrank_eq_finrank_add_gap W) h_vg h_v_even
    (even_selmer_codim B W halt hrad) h_g h_ne

/-- **The `g ≤ 21` criterion, assembled**: no second-descent input at all. -/
theorem rank_eq_twenty_eight_of_g_le_twenty_one
    (r g w : ℕ) (W : Submodule (ZMod 2) V)
    (h_lower : 28 ≤ r) (h_rw : r ≤ w) (hw : w = finrank (ZMod 2) W)
    (h_vg : finrank (ZMod 2) V ≤ g + 8) (h_v_even : Even (finrank (ZMod 2) V))
    (h_g : g ≤ 21) : r = 28 := by
  subst hw
  refine Elkies28Parity.rank_eq_twenty_eight_of_g_le_twenty_one r
    (finrank (ZMod 2) V) (finrank (ZMod 2) W) g
    (finrank (ZMod 2) V - finrank (ZMod 2) W) h_lower h_rw
    (finrank_eq_finrank_add_gap W) h_vg h_v_even h_g

#print axioms even_selmer_codim
#print axioms two_le_selmer_codim
#print axioms finrank_eq_finrank_add_gap
#print axioms rank_eq_twenty_eight_of_g_le_twenty_three
#print axioms rank_eq_twenty_eight_of_g_le_twenty_one

/-- **A certified nonzero pairing value forces `c ≠ 0`.**  If `B x y ≠ 0` for some
pair, then `W ≠ ⊤`, so `finrank V - finrank W ≠ 0`. -/
theorem codim_ne_zero_of_pairing_value (B : LinearMap.BilinForm (ZMod 2) V)
    (W : Submodule (ZMod 2) V) (hrad : W = LinearMap.ker B) {x y : V} (hxy : B x y ≠ 0) :
    finrank (ZMod 2) V - finrank (ZMod 2) W ≠ 0 := by
  intro hzero
  have hle : finrank (ZMod 2) W ≤ finrank (ZMod 2) V := by
    simpa using Submodule.finrank_mono (R := ZMod 2) (M := V) (s := W) (t := ⊤) le_top
  have heq : finrank (ZMod 2) W = finrank (ZMod 2) V := by omega
  have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq heq
  have hker : LinearMap.ker B = ⊤ := by rw [← hrad]; exact htop
  have hB : B = 0 := LinearMap.ker_eq_top.mp hker
  simp [hB] at hxy

/-- **One certified nonzero Cassels–Tate value gives `c ≥ 2`.** -/
theorem two_le_selmer_codim_of_pairing_value (B : LinearMap.BilinForm (ZMod 2) V)
    (W : Submodule (ZMod 2) V) (halt : B.IsAlt) (hrad : W = LinearMap.ker B) {x y : V}
    (hxy : B x y ≠ 0) : 2 ≤ finrank (ZMod 2) V - finrank (ZMod 2) W :=
  Elkies28Parity.two_le_of_even_of_ne_zero (even_selmer_codim B W halt hrad)
    (codim_ne_zero_of_pairing_value B W hrad hxy)

/-- **The `g ≤ 23` criterion from one explicit nonzero pairing value.**  This is the
end-to-end form: the only second-descent input is a pair of Selmer classes with a
nonzero Cassels–Tate value. -/
theorem rank_eq_twenty_eight_of_g_le_twenty_three_of_pairing_value
    (B : LinearMap.BilinForm (ZMod 2) V) (W : Submodule (ZMod 2) V)
    (halt : B.IsAlt) (hrad : W = LinearMap.ker B) {x y : V} (hxy : B x y ≠ 0)
    (r g : ℕ) (h_lower : 28 ≤ r) (h_rw : r ≤ finrank (ZMod 2) W)
    (h_vg : finrank (ZMod 2) V ≤ g + 8) (h_v_even : Even (finrank (ZMod 2) V))
    (h_g : g ≤ 23) : r = 28 :=
  rank_eq_twenty_eight_of_g_le_twenty_three B W halt hrad r g h_lower h_rw h_vg h_v_even h_g
    (codim_ne_zero_of_pairing_value B W hrad hxy)

#print axioms codim_ne_zero_of_pairing_value
#print axioms two_le_selmer_codim_of_pairing_value
#print axioms rank_eq_twenty_eight_of_g_le_twenty_three_of_pairing_value

/-- **`c` is literally the dimension of the quotient `V ⧸ W`** on which the
Cassels--Tate pairing is nondegenerate. -/
theorem finrank_quotient_eq_gap (W : Submodule (ZMod 2) V) :
    finrank (ZMod 2) (V ⧸ W) = finrank (ZMod 2) V - finrank (ZMod 2) W :=
  Submodule.finrank_quotient W

/-- **The pairing space `V ⧸ W` has even dimension** — `Even c` in the quotient
form used in the literature. -/
theorem even_finrank_quotient_of_radical (B : LinearMap.BilinForm (ZMod 2) V)
    (W : Submodule (ZMod 2) V) (halt : B.IsAlt) (hrad : W = LinearMap.ker B) :
    Even (finrank (ZMod 2) (V ⧸ W)) := by
  rw [finrank_quotient_eq_gap]
  exact even_selmer_codim B W halt hrad

#print axioms finrank_quotient_eq_gap
#print axioms even_finrank_quotient_of_radical

/-- **The full input bundle, as named fields.**  Every arithmetic-geometry input
that the parity reduction consumes is a field here, so a future proof has a single
place to fill in.  The fields are `def`-hypotheses, not axioms. -/
structure ParityInputs where
  /-- Mordell--Weil rank of `E`. -/
  r : ℕ
  /-- `dim_{𝔽₂} Sel₂(E/ℚ)`. -/
  v : ℕ
  /-- `dim_{𝔽₂} im(Sel₄(E/ℚ) → Sel₂(E/ℚ))`. -/
  w : ℕ
  /-- `dim_{𝔽₂} Cl(K28)[2]`. -/
  g : ℕ
  /-- `c = v - w`, the codimension of the `4`-descent image. -/
  c : ℕ
  /-- The 28 published independent points. -/
  lower : 28 ≤ r
  /-- Kummer functoriality plus trivial rational torsion. -/
  rank_le_w : r ≤ w
  /-- `c = v - w`, additively. -/
  v_eq : v = w + c
  /-- Brumer--Kramer. -/
  v_le_g_add_eight : v ≤ g + 8
  /-- Dokchitser--Dokchitser parity, root number `+1`. -/
  v_even : Even v
  /-- Cassels--Tate: the pairing on `V/W` is nondegenerate alternating
  (`even_finrank_quotient_of_radical`). -/
  c_even : Even c

namespace ParityInputs

/-- The `g ≤ 21` criterion: nothing beyond the bundle. -/
theorem rank_eq_twenty_eight_of_g_le_twenty_one (P : ParityInputs) (hg : P.g ≤ 21) :
    P.r = 28 :=
  Elkies28Parity.rank_eq_twenty_eight_of_g_le_twenty_one P.r P.v P.w P.g P.c P.lower
    P.rank_le_w P.v_eq P.v_le_g_add_eight P.v_even hg

/-- The `g ≤ 23` criterion with one nonzero pairing value. -/
theorem rank_eq_twenty_eight_of_g_le_twenty_three (P : ParityInputs) (hg : P.g ≤ 23)
    (hc : P.c ≠ 0) : P.r = 28 :=
  Elkies28Parity.rank_eq_twenty_eight_of_g_le_twenty_three_of_nonzero_pairing P.r P.v P.w P.g
    P.c P.lower P.rank_le_w P.v_eq P.v_le_g_add_eight P.v_even P.c_even hg hc

/-- The `g ≤ 25` criterion with pairing codimension `c ≥ 4`. -/
theorem rank_eq_twenty_eight_of_g_le_twenty_five (P : ParityInputs) (hg : P.g ≤ 25)
    (hc : 4 ≤ P.c) : P.r = 28 :=
  Elkies28Parity.rank_eq_twenty_eight_of_g_le_twenty_five_of_codim P.r P.v P.w P.g P.c P.lower
    P.rank_le_w P.v_eq P.v_le_g_add_eight P.v_even P.c_even hg hc

end ParityInputs

#print axioms ParityInputs.rank_eq_twenty_eight_of_g_le_twenty_one
#print axioms ParityInputs.rank_eq_twenty_eight_of_g_le_twenty_three
#print axioms ParityInputs.rank_eq_twenty_eight_of_g_le_twenty_five

/-- **Where a class-count bound plugs in.**  If a future proof supplies
`2 ^ g ≤ #C` (the `𝔽₂`-rank bound for the class group `C` of `K28`) and the
class-number bound `#C < 2 ^ 22`, then `g ≤ 21` and the parity chain closes with no
second-descent input at all.

The hypothesis `2 ^ g ≤ #C` is deliberately *not* reproved here: it is the
interface contract of the class-group direction.  (The claim `v₂(#C) = g`, which an
earlier note suggested, is false in general and is not used.) -/
theorem rank_eq_twenty_eight_of_card_bound (P : ParityInputs) (hclass : ℕ)
    (h_rank_bound : 2 ^ P.g ≤ hclass) (h_card : hclass < 2 ^ 22) : P.r = 28 := by
  have hg : P.g < 22 :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt h_rank_bound h_card)
  exact P.rank_eq_twenty_eight_of_g_le_twenty_one (by omega)

#print axioms rank_eq_twenty_eight_of_card_bound

end Elkies28Criterion
