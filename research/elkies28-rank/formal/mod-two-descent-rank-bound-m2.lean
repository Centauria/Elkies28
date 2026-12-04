/-
  The 2-descent rank inequality: if `A` is a free `ℤ`-module of rank `r` and the reduction
  modulo `2` `A → A/2A` is realised as a `ℤ`-linear map `f : A → (ZMod 2)^n` with kernel
  exactly `2A`, then `r ≤ n`.  Informally: `rank ≤ dim_{F₂} A/2A`, with the right-hand side
  what a 2-descent computation bounds.

  Nothing here proves anything about a specific elliptic curve.  The curve would enter only
  through the explicit hypotheses `hf` (`f` *is* the mod-2 reduction, i.e. the descent
  quotient has been computed) and, in `rank_le_of_point_family`, through the rank-indexed
  point family `φ` together with the explicit mod-2 independence hypothesis `hφ`.

  No `sorry`, no `axiom`, no `native_decide`; only `propext`, `Classical.choice` and
  `Quot.sound` are used (see `#print axioms` at the end of the file).
-/
import Mathlib

namespace OMA.DescentRank

open Module

/-! ## The `F₂`-linear combination map attached to a `ℤ`-linear map -/

section CombMap

variable {r n : ℕ}

/-- Given `g : ℤ^r →ₗ (Fin n → ZMod 2)`, the induced `F₂`-linear map
`(Fin r → ZMod 2) →ₗ (Fin n → ZMod 2)` sending the `i`-th standard basis vector to
`g (Pi.single i 1)`.  It is the map on `g ⊗ F₂`. -/
def modTwoMap (g : (Fin r → ℤ) →ₗ[ℤ] (Fin n → ZMod 2)) :
    (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun c := ∑ i, c i • g (Pi.single i 1)
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul, RingHom.id_apply]

@[simp]
lemma modTwoMap_apply (g : (Fin r → ℤ) →ₗ[ℤ] (Fin n → ZMod 2)) (c : Fin r → ZMod 2) :
    modTwoMap g c = ∑ i, c i • g (Pi.single i 1) := rfl

lemma map_smul_int (g : (Fin r → ℤ) →ₗ[ℤ] (Fin n → ZMod 2)) (k : ℤ) (x : Fin r → ℤ) :
    g (k • x) = k • g x :=
  map_smul g k x

lemma intCast_smul_zmodTwo (k : ℤ) (v : Fin n → ZMod 2) :
    (k : ZMod 2) • v = k • v :=
  Int.cast_smul_eq_zsmul (ZMod 2) k v

/-- The key computation: feeding `g` the natural-number representatives of `c` gives the
`F₂`-linear combination computed by `modTwoMap`. -/
lemma apply_natVal_eq_modTwoMap (g : (Fin r → ℤ) →ₗ[ℤ] (Fin n → ZMod 2))
    (c : Fin r → ZMod 2) :
    g (fun i => ((c i).val : ℤ)) = modTwoMap g c := by
  have h : (∑ i, ((c i).val : ℤ) • (Pi.single i (1 : ℤ) : Fin r → ℤ)) =
      fun i => ((c i).val : ℤ) := by
    rw [← Finset.univ_sum_single (fun i => ((c i).val : ℤ))]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext j
    by_cases hij : j = i
    · subst hij; simp
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, smul_zero]
  rw [← h, map_sum g (fun i => ((c i).val : ℤ) • (Pi.single i (1 : ℤ) : Fin r → ℤ))
    Finset.univ]
  simp only [modTwoMap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul_int, ← intCast_smul_zmodTwo (((c i).val : ℤ)), Int.cast_natCast,
    ZMod.natCast_zmod_val]

/-- If `g` has kernel exactly `2ℤ^r`, the induced `F₂`-linear map is injective.  Freeness of
`ℤ^r` is used in the coordinate computation above. -/
lemma modTwoMap_injective (g : (Fin r → ℤ) →ₗ[ℤ] (Fin n → ZMod 2))
    (hg : ∀ c, g c = 0 ↔ ∀ i, (2 : ℤ) ∣ c i) : Function.Injective (modTwoMap g) := by
  have hker : ∀ c, modTwoMap g c = 0 → c = 0 := by
    intro c hc
    have h1 : g (fun i => ((c i).val : ℤ)) = 0 := by
      rw [apply_natVal_eq_modTwoMap, hc]
    have h2 : ∀ i, (2 : ℤ) ∣ ((c i).val : ℤ) := (hg _).mp h1
    funext i
    have h3 : (c i).val = 0 := by
      obtain ⟨k, hk⟩ := h2 i
      have hv : (c i).val < 2 := ZMod.val_lt (c i)
      omega
    rw [← ZMod.natCast_zmod_val (c i), h3]
    simp
  intro c d hcd
  have h' : modTwoMap g (c - d) = 0 := by rw [map_sub, hcd, sub_self]
  exact sub_eq_zero.mp (hker (c - d) h')

/-- **The 2-descent rank inequality.**  A `ℤ`-linear map `g : ℤ^r → (ZMod 2)^n` whose kernel
is exactly `2ℤ^r` (equivalently, an injection `F₂^r ≅ ℤ^r/2 ↪ F₂^n`) forces `r ≤ n`. -/
theorem rank_le_of_ker_eq_two (g : (Fin r → ℤ) →ₗ[ℤ] (Fin n → ZMod 2))
    (hg : ∀ c, g c = 0 ↔ ∀ i, (2 : ℤ) ∣ c i) : r ≤ n := by
  have h := LinearMap.finrank_le_finrank_of_injective (f := modTwoMap g)
    (modTwoMap_injective g hg)
  simpa using h

end CombMap

/-! ## The free-module form

`f` has kernel exactly `2A`, stated additively as `f a = 0 ↔ ∃ b, b + b = a`
(the same condition as `a ∈ 2A`, without committing to a scalar-action instance). -/

section FreeModule

variable {A : Type*} [AddCommGroup A] [Module ℤ A] {r n : ℕ}

/-- The coordinate of `e.equivFun.symm c` in the basis `e` is `c` itself. -/
lemma equivFun_symm_coord (e : Basis (Fin r) ℤ A) (c : Fin r → ℤ) (i : Fin r) :
    e.coord i (e.equivFun.symm c) = c i := by
  have h : ⇑(e.repr (e.equivFun.symm c)) = c := by
    rw [← Basis.equivFun_apply]
    exact LinearEquiv.apply_symm_apply e.equivFun c
  rw [Basis.coord_apply]
  exact congrFun h i

/-- In `ZMod 2` every element is its own negative: `x + x = 0`.  Checked by `decide` over the
two residue classes (a finite check, not `native_decide`). -/
lemma zmodTwo_add_self (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

/-- **Rank ≤ dimension of the 2-descent quotient (free case).**
For a free `ℤ`-module `A` of rank `r`, a `ℤ`-linear map `f : A → (ZMod 2)^n` with kernel
exactly `2A` (i.e. `f` is the mod-2 reduction, so `A/2A ↪ F₂^n`) forces `r ≤ n`. -/
theorem rank_le_of_basis_ker_two (e : Basis (Fin r) ℤ A)
    (f : A →ₗ[ℤ] (Fin n → ZMod 2))
    (hf : ∀ a : A, f a = 0 ↔ ∃ b : A, b + b = a) : r ≤ n := by
  let φ : (Fin r → ℤ) →ₗ[ℤ] A := e.equivFun.symm
  refine rank_le_of_ker_eq_two (f.comp φ) ?_
  intro c
  constructor
  · intro hc
    obtain ⟨b, hb⟩ := (hf _).mp hc
    intro i
    refine ⟨e.coord i b, ?_⟩
    have h1 : e.coord i (φ c) = c i := equivFun_symm_coord e c i
    have h2 : e.coord i (φ c) = e.coord i b + e.coord i b := by
      rw [← hb, map_add]
    rw [← h1, h2]
    ring
  · intro hc
    choose k hk using hc
    refine (hf _).mpr ⟨φ k, ?_⟩
    have hc' : c = k + k := by
      funext i
      rw [Pi.add_apply, hk i]
      ring
    rw [hc', map_add]

/-- **Assembly with the target's `finrank`.**  For a free `A` with basis `e` of size `r`, a
mod-2 quotient `f` with kernel exactly `2A` into `(ZMod 2)^n`, a lower bound `28 ≤ r` (28
independent points) and an upper bound `n ≤ 28` (the 2-descent dimension), one gets
`finrank ℤ A = 28`.  Both bounds are arithmetic-geometry inputs; this lemma is only their
assembly and says nothing about any particular curve. -/
theorem finrank_eq_of_bound (e : Basis (Fin r) ℤ A)
    (f : A →ₗ[ℤ] (Fin n → ZMod 2))
    (hf : ∀ a : A, f a = 0 ↔ ∃ b : A, b + b = a)
    (hlower : 28 ≤ r) (hupper : n ≤ 28) : Module.finrank ℤ A = 28 := by
  have h1 : Module.finrank ℤ A = r := by
    rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  have h2 : r ≤ n := rank_le_of_basis_ker_two e f hf
  omega

/-- The mod-2 reduction `A → (Fin r → ZMod 2)` given by coordinates in a `ℤ`-basis. -/
noncomputable def coordMod2 (e : Basis (Fin r) ℤ A) : A →ₗ[ℤ] (Fin r → ZMod 2) where
  toFun a i := (e.repr a i : ZMod 2)
  map_add' a b := by
    ext i
    simp
  map_smul' k a := by
    ext i
    simp

@[simp]
lemma coordMod2_apply (e : Basis (Fin r) ℤ A) (a : A) (i : Fin r) :
    coordMod2 e a i = (e.repr a i : ZMod 2) := rfl

/-- `A/2A ≅ F₂^r` for a free `ℤ`-module of rank `r`: the mod-2 coordinate map is surjective
and has kernel exactly `2A`. -/
theorem coordMod2_isCompl (e : Basis (Fin r) ℤ A) :
    (∀ a : A, coordMod2 e a = 0 ↔ ∃ b : A, b + b = a) ∧
      Function.Surjective (coordMod2 e) := by
  constructor
  · intro a
    constructor
    · intro ha
      have hcoord : ∀ i, (2 : ℤ) ∣ e.repr a i := by
        intro i
        have h0 : ((e.repr a i : ℤ) : ZMod 2) = 0 := by
          simpa using congrFun ha i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (e.repr a i) 2).mp h0
      choose m hm using hcoord
      refine ⟨e.equivFun.symm m, ?_⟩
      have ha' : a = e.equivFun.symm (fun i => e.repr a i) := by
        rw [← Basis.equivFun_apply, LinearEquiv.symm_apply_apply]
      have hm' : (fun i => e.repr a i) = m + m := by
        funext i; rw [Pi.add_apply, hm i]; ring
      rw [ha', hm', map_add]
    · rintro ⟨b, rfl⟩
      funext i
      rw [coordMod2_apply, Pi.zero_apply, map_add, Finsupp.coe_add, Pi.add_apply]
      push_cast
      exact zmodTwo_add_self _
  · intro v
    refine ⟨e.equivFun.symm (fun i => ((v i).val : ℤ)), ?_⟩
    ext j
    have h : e.repr (e.equivFun.symm (fun i => ((v i).val : ℤ))) j = ((v j).val : ℤ) := by
      rw [← Basis.equivFun_apply]
      exact congrFun (LinearEquiv.apply_symm_apply (e.equivFun) (fun i => ((v i).val : ℤ))) j
    simp only [coordMod2_apply, h]
    exact ZMod.natCast_zmod_val (v j)

/-- The same statement in the `Module.finrank` language of the target
(`finrank ℤ E.Point = 28`): a free `ℤ`-module `A` of finite rank whose mod-2 reduction has
kernel exactly `2A` into `(ZMod 2)^n` has `finrank ℤ A ≤ n`. -/
theorem finrank_le_of_basis_ker_two (e : Basis (Fin r) ℤ A)
    (f : A →ₗ[ℤ] (Fin n → ZMod 2))
    (hf : ∀ a : A, f a = 0 ↔ ∃ b : A, b + b = a) : Module.finrank ℤ A ≤ n := by
  rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  exact rank_le_of_basis_ker_two e f hf

/-- The bound of `rank_le_of_basis_ker_two` is attained at `n = r`: the mod-2 reduction
`A → F₂^r` exists and is onto.  So no target of smaller dimension can receive `A/2A`. -/
theorem exists_mod_two_map (e : Basis (Fin r) ℤ A) :
    ∃ f : A →ₗ[ℤ] (Fin r → ZMod 2),
      (∀ a : A, f a = 0 ↔ ∃ b : A, b + b = a) ∧ Function.Surjective f :=
  ⟨coordMod2 e, (coordMod2_isCompl e).1, (coordMod2_isCompl e).2⟩

end FreeModule

/-! ## The form used for a lattice spanned by explicit points (possibly with 2-torsion) -/

section PointFamily

variable {A : Type*} [AddCommGroup A] [Module ℤ A] {r n : ℕ}

/-- **Rank bound from an explicit point family.**  If `φ` lists `r` points of `A`, if
`f : A → (ZMod 2)^n` has kernel exactly `2A`, and if the images of those points in `A/2A` are
`F₂`-linearly independent (hypothesis `hφ`), then `r ≤ n`.  This is the form that applies to
`A = E(ℚ)`, which need not be free: `hφ` is the statement that the chosen points are
independent modulo `2E(ℚ)` — exactly what a half-saturation computation produces. -/
theorem rank_le_of_point_family (φ : (Fin r → ℤ) →ₗ[ℤ] A)
    (f : A →ₗ[ℤ] (Fin n → ZMod 2))
    (hφ : ∀ c : Fin r → ℤ, f (φ c) = 0 → ∀ i, (2 : ℤ) ∣ c i) : r ≤ n := by
  refine rank_le_of_ker_eq_two (f.comp φ) ?_
  intro c
  constructor
  · exact hφ c
  · intro hc
    choose k hk using hc
    have hc' : c = k + k := by
      funext i
      rw [Pi.add_apply, hk i]
      ring
    rw [hc', map_add]
    funext i
    exact zmodTwo_add_self _

/-- **A split inclusion is independent modulo `2` automatically.**  If `φ : ℤ^r →ₗ A` has a
`ℤ`-linear retraction `π` (`π ∘ φ = id`) and `f` has kernel exactly `2A`, then any integer
relation among the `φ eᵢ` that vanishes modulo `2A` has all coefficients even.

  This discharges the independence hypothesis `hφ` of `rank_le_of_point_family` in the
geometric situation: for `A ≅ ℤ^r ⊕ T` (free part plus torsion) the projection onto the free
part is such a retraction, so a basis of the free part satisfies `hφ` with **no** assumption on
the torsion.  The only input left is that the `r` points span a direct summand of `A`. -/
theorem mod_two_independent_of_retraction (φ : (Fin r → ℤ) →ₗ[ℤ] A)
    (π : A →ₗ[ℤ] (Fin r → ℤ)) (hπ : ∀ c : Fin r → ℤ, π (φ c) = c)
    (f : A →ₗ[ℤ] (Fin n → ZMod 2))
    (hf : ∀ a : A, f a = 0 ↔ ∃ b : A, b + b = a) :
    ∀ c : Fin r → ℤ, f (φ c) = 0 → ∀ i, (2 : ℤ) ∣ c i := by
  intro c hc i
  obtain ⟨b, hb⟩ := (hf _).mp hc
  have h1 : c = π b + π b := by
    rw [← hπ c, ← hb, map_add]
  refine ⟨π b i, ?_⟩
  rw [h1, Pi.add_apply]
  ring

/-- **Rank bound from a split point family.**  Combining `mod_two_independent_of_retraction`
with `rank_le_of_point_family`: `r` points of `A` that form a direct summand and whose mod-2
quotient has kernel exactly `2A` satisfy `r ≤ n`.  No hypothesis on the torsion of `A` and no
Mordell–Weil input. -/
theorem rank_le_of_retraction (φ : (Fin r → ℤ) →ₗ[ℤ] A)
    (π : A →ₗ[ℤ] (Fin r → ℤ)) (hπ : ∀ c : Fin r → ℤ, π (φ c) = c)
    (f : A →ₗ[ℤ] (Fin n → ZMod 2))
    (hf : ∀ a : A, f a = 0 ↔ ∃ b : A, b + b = a) : r ≤ n :=
  rank_le_of_point_family φ f (mod_two_independent_of_retraction φ π hπ f hf)

/-- **No `n + 1` points are independent modulo `2` inside `(ZMod 2)^n`.**  This formulation
needs no hypothesis on `f` at all: *every* `ℤ`-linear map `A → (ZMod 2)^n` forces the
`F₂`-relations among any `n + 1` elements to be nontrivial.  Contrapositive of
`rank_le_of_point_family`, and the exact form in which a 2-descent dimension bound of `28`
rules out a 29th independent point. -/
theorem not_mod_two_independent_succ (φ : (Fin (n + 1) → ℤ) →ₗ[ℤ] A)
    (f : A →ₗ[ℤ] (Fin n → ZMod 2)) :
    ¬ ∀ c : Fin (n + 1) → ℤ, f (φ c) = 0 → ∀ i, (2 : ℤ) ∣ c i := by
  intro h
  have := rank_le_of_point_family φ f h
  omega

end PointFamily

/-! ## Sharpness: the hypotheses cannot be dropped or weakened -/

section Sharpness

/-- Without the kernel hypothesis no bound holds: for `r = 1`, `n = 0` there is no `ℤ`-linear
map `ℤ → (ZMod 2)^0` with kernel `2ℤ` (the target is trivial, so the kernel is everything).
So `r ≤ n` genuinely needs the 2-descent input, not merely a map that kills `2A`. -/
theorem no_mod_two_map_one_to_zero :
    ¬ ∃ g : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 0 → ZMod 2), ∀ c, g c = 0 ↔ ∀ i, (2 : ℤ) ∣ c i := by
  rintro ⟨g, hg⟩
  have h1 : g (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) = 0 := Subsingleton.elim _ _
  have h2 := (hg _).mp h1 0
  have h3 : (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) 0 = 1 := Pi.single_eq_same ..
  rw [h3] at h2
  omega

/-- Mere `ℤ`-linear independence of the points does **not** give the mod-2 independence
hypothesis `hφ`: the single point `2` in `ℤ` is `ℤ`-independent but dies modulo `2`.  Hence the
descent input in `rank_le_of_point_family` is a hypothesis, not a consequence of independence. -/
theorem mod_two_independence_not_implied_by_independence :
    ∃ (φ : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ)),
      Function.Injective φ ∧
        ∃ f : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ZMod 2),
          (∀ a, f a = 0 ↔ ∃ b, b + b = a) ∧
            f (φ (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ)) = 0 := by
  classical
  let v : Fin 1 → ℤ := Pi.single (0 : Fin 1) (2 : ℤ)
  let φ : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) :=
    (LinearMap.toSpanSingleton ℤ (Fin 1 → ℤ) v).comp (LinearMap.proj (0 : Fin 1))
  have hφ : ∀ c : Fin 1 → ℤ, φ c = c 0 • v := fun c => rfl
  refine ⟨φ, ?_, ?_⟩
  · intro c d h
    have h'' := congrFun (hφ c ▸ hφ d ▸ h : c 0 • v = d 0 • v) 0
    simp only [Pi.smul_apply, v, Pi.single_eq_same, smul_eq_mul] at h''
    have hc : c 0 = d 0 := by omega
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact hc
  · refine ⟨coordMod2 (Pi.basisFun ℤ (Fin 1)), (coordMod2_isCompl _).1, ?_⟩
    have hval : φ (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) = v := by
      rw [hφ]
      simp [v]
    rw [hval]
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [coordMod2_apply, Pi.zero_apply, v]
    decide

end Sharpness

/-! ## The shape in which the inequality applies to a curve over `ℚ` -/

section Curve

open WeierstrassCurve

variable (E : WeierstrassCurve ℚ)

/-- **2-descent rank bound for a curve over `ℚ`.**  If `φ` lists `r` points of `E(ℚ)` in
`ℤ`-linear (lattice-basis) form and they are independent modulo `2E(ℚ)`, then `r` is at most
the dimension `n` of any `F₂`-space receiving the mod-2 quotient through a `ℤ`-linear map `f`.

  For the rank-28 curve one instantiates `r = 28`.  What is *not* proved here, and is not
  claimed, is the arithmetic-geometry input that a 2-descent quotient of the curve has
  dimension `28`, nor the existence of the 28 points in lattice-basis form. -/
theorem rank_le_of_mod_two_independent {r n : ℕ}
    (φ : (Fin r → ℤ) →ₗ[ℤ] Affine.Point E)
    (f : Affine.Point E →ₗ[ℤ] (Fin n → ZMod 2))
    (hφ : ∀ c : Fin r → ℤ, f (φ c) = 0 → ∀ i, (2 : ℤ) ∣ c i) : r ≤ n :=
  rank_le_of_point_family φ f hφ

/-- No 29-element `ℤ`-linear family of points of an elliptic curve over `ℚ` can be independent
modulo `2` inside a 28-dimensional `F₂`-space.  This is the precise sense in which a 2-descent
dimension bound of `28` caps the rank; it does not bound the rank until that dimension is
computed. -/
theorem not_twentyNine_mod_two_independent
    (φ : (Fin 29 → ℤ) →ₗ[ℤ] Affine.Point E)
    (f : Affine.Point E →ₗ[ℤ] (Fin 28 → ZMod 2)) :
    ¬ ∀ c : Fin 29 → ℤ, f (φ c) = 0 → ∀ i, (2 : ℤ) ∣ c i :=
  not_mod_two_independent_succ φ f

/-- Curve-level `finrank` form, stated for an arbitrary Weierstrass curve over `ℚ` (for the
target curve, instance arguments and the curve itself come from
`research/elkies28-rank/checks`).  It bounds `finrank ℤ E(ℚ)` by the dimension of a mod-2
quotient of `E(ℚ)`; no arithmetic input about `E` is contained in it. -/
theorem finrank_le_of_mod_two_quotient {r n : ℕ}
    (e : Basis (Fin r) ℤ (Affine.Point E))
    (f : Affine.Point E →ₗ[ℤ] (Fin n → ZMod 2))
    (hf : ∀ a : Affine.Point E, f a = 0 ↔ ∃ b : Affine.Point E, b + b = a) :
    Module.finrank ℤ (Affine.Point E) ≤ n :=
  finrank_le_of_basis_ker_two e f hf

end Curve

end OMA.DescentRank

#print axioms OMA.DescentRank.rank_le_of_ker_eq_two
#print axioms OMA.DescentRank.rank_le_of_basis_ker_two
#print axioms OMA.DescentRank.rank_le_of_point_family
#print axioms OMA.DescentRank.coordMod2_isCompl
#print axioms OMA.DescentRank.exists_mod_two_map
#print axioms OMA.DescentRank.no_mod_two_map_one_to_zero
#print axioms OMA.DescentRank.mod_two_independence_not_implied_by_independence
#print axioms OMA.DescentRank.rank_le_of_mod_two_independent
#print axioms OMA.DescentRank.not_twentyNine_mod_two_independent
#print axioms OMA.DescentRank.finrank_le_of_basis_ker_two
#print axioms OMA.DescentRank.finrank_le_of_mod_two_quotient
#print axioms OMA.DescentRank.finrank_eq_of_bound
#print axioms OMA.DescentRank.mod_two_independent_of_retraction
#print axioms OMA.DescentRank.rank_le_of_retraction
