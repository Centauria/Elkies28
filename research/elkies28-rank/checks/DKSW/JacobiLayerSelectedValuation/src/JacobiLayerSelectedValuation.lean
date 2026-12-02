import ClassicalJacobiLayer

/-!
# Jacobi-layer valuations at a degree-one selected place

`ClassicalJacobiLayer` proves that the actual Jacobi-layer unit has valuation one
away from the selected rational prime.  This file supplies the complementary
normalized order formula above that prime when the chosen layer place has
ramification index and inertia degree one over `ℚ`.  Those hypotheses are the
honest degree-one splitting input used to identify the layer and rational
normalizations.  No stickelberger-unit or character-reading statement is assumed.
-/

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal

variable {p c : ℕ} [hp : Fact p.Prime] {B : ClosurePlace}
  {J : QZ → DiscreteUnits Ω}

/-- At a degree-one place, the actual Jacobi-layer unit has the explicit
Stickelberger order on every place over the selected rational prime. -/
lemma neg_log_valuation_jacobiLayerUnit_of_degree_one
    {ℓ : ℕ} [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [Algebra E Ω] (b : ℕ)
    (hJ : IsJacobiFamily p B c (ℓ ^ b) J)
    (hB : B.valuation (p : Ω) < 1)
    {x : QZ} (hx : (ℓ ^ b) • x = 0)
    {A : ClosurePlace} {w : FinPlace (layerField ℓ E b)}
    (hA : IsPlaceOver A (ratPlace hp.out)) (hAw : IsPlaceOver A w)
    (hram : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (hinertia : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1) :
    ∃ a : ℕ, -((w.valuation (layerField ℓ E b)
      (jacobiLayerUnit E b hJ hx : layerField ℓ E b)).log : ℤ) =
      floorDiff c (a • x) := by
  let H' : IntermediateField ℚ Ω :=
    (IsScalarTower.toAlgHom ℚ (layerField ℓ E b) Ω).fieldRange
  letI : FiniteDimensional ℚ H' :=
    (AlgEquiv.ofInjectiveField
      (IsScalarTower.toAlgHom ℚ (layerField ℓ E b) Ω)).toLinearEquiv.finiteDimensional
  let U : Subgroup Gal(Ω/ℚ) := fixingSubgroup Gal(Ω/ℚ) (H' : Set Ω)
  letI : Fact U.IsOpen := ⟨H'.fixingSubgroup_isOpen⟩
  have hU : fixingSubgroup Gal(Ω/ℚ)
      (Set.range (algebraMap (layerField ℓ E b) Ω)) = U := rfl
  letI : IsProGalois U (layerField ℓ E b) Ω :=
    IsProGalois.of_fixingSubgroup_eq (K := ℚ) hU
  have hdecomp : decompGroup Gal(Ω/ℚ) A ≤ U :=
    hA.decompGroup_le_of_ramificationIdx_eq_one_of_inertiaDeg_eq_one
      U hAw hram hinertia
  have hord : ordRat (layerField ℓ E b) A = ordRat ℚ A := by
    simpa only using ((hA.ramification_in_tower U hAw).1 hdecomp).2
  have hof : DiscreteUnits.ofBase U Ω
      (.ofMul (jacobiLayerUnit E b hJ hx)) = J x := by
    ext
    rfl
  have hbase := hAw.ordRat_ofBase (Γ := U) (jacobiLayerUnit E b hJ hx)
  rw [hof, hord] at hbase
  have hAp : A.valuation (p : Ω) < 1 := by
    simpa [q_ratPlace] using hA.valuation_q_lt_one
  obtain ⟨σ, a, ha, hordA⟩ :=
    exists_cyclotomicChar_ordRat_jacobi_eq hJ hB hx A hAp
  rw [hordA] at hbase
  exact ⟨a, by exact_mod_cast hbase.symm⟩

end New.OddPart

#print axioms New.OddPart.neg_log_valuation_jacobiLayerUnit_of_degree_one

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal

variable {p c : ℕ} [hp : Fact p.Prime] {B : ClosurePlace}
  {J : QZ → DiscreteUnits Ω}

/-- At the Jacobi base place the order is the original coefficient itself,
without an unspecified conjugation multiplier. -/
lemma neg_log_valuation_jacobiLayerUnit_at_base
    {ℓ : ℕ} [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [Algebra E Ω] (b : ℕ)
    (hJ : IsJacobiFamily p B c (ℓ ^ b) J)
    {x : QZ} (hx : (ℓ ^ b) • x = 0)
    {w : FinPlace (layerField ℓ E b)}
    (hA : IsPlaceOver B (ratPlace hp.out)) (hAw : IsPlaceOver B w)
    (hram : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (hinertia : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1) :
    -((w.valuation (layerField ℓ E b)
      (jacobiLayerUnit E b hJ hx : layerField ℓ E b)).log : ℤ) =
      floorDiff c x := by
  let H' : IntermediateField ℚ Ω :=
    (IsScalarTower.toAlgHom ℚ (layerField ℓ E b) Ω).fieldRange
  letI : FiniteDimensional ℚ H' :=
    (AlgEquiv.ofInjectiveField
      (IsScalarTower.toAlgHom ℚ (layerField ℓ E b) Ω)).toLinearEquiv.finiteDimensional
  let U : Subgroup Gal(Ω/ℚ) := fixingSubgroup Gal(Ω/ℚ) (H' : Set Ω)
  letI : Fact U.IsOpen := ⟨H'.fixingSubgroup_isOpen⟩
  have hU : fixingSubgroup Gal(Ω/ℚ)
      (Set.range (algebraMap (layerField ℓ E b) Ω)) = U := rfl
  letI : IsProGalois U (layerField ℓ E b) Ω :=
    IsProGalois.of_fixingSubgroup_eq (K := ℚ) hU
  have hdecomp : decompGroup Gal(Ω/ℚ) B ≤ U :=
    hA.decompGroup_le_of_ramificationIdx_eq_one_of_inertiaDeg_eq_one
      U hAw hram hinertia
  have hord : ordRat (layerField ℓ E b) B = ordRat ℚ B := by
    simpa only using ((hA.ramification_in_tower U hAw).1 hdecomp).2
  have hof : DiscreteUnits.ofBase U Ω
      (.ofMul (jacobiLayerUnit E b hJ hx)) = J x := by
    ext
    rfl
  have hbase := hAw.ordRat_ofBase (Γ := U) (jacobiLayerUnit E b hJ hx)
  rw [hof, hord, hJ.ordRat_eq hx] at hbase
  exact_mod_cast hbase.symm

end New.OddPart

#print axioms New.OddPart.neg_log_valuation_jacobiLayerUnit_at_base

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal

variable {p c : ℕ} [hp : Fact p.Prime] {B : ClosurePlace}

/-- The Gauss-sum/Jacobi construction supplies an actual layer unit with unit
archimedean norms, unit valuations away from `p`, and the explicit selected-place
orders proved above.  The modulus congruence is the only Jacobi-family input. -/
lemma exists_jacobiLayerUnit_norm_valuation_and_degree_one_orders
    {ℓ : ℕ} [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [Algebra E Ω] (b : ℕ)
    (hB : B.valuation (p : Ω) < 1) (hpM : p ≡ 1 [MOD ℓ ^ b])
    {x : QZ} (hx : (ℓ ^ b) • x = 0)
    {A : ClosurePlace} {w : FinPlace (layerField ℓ E b)}
    (hA : IsPlaceOver A (ratPlace hp.out)) (hAw : IsPlaceOver A w)
    (hram : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (hinertia : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1) :
    ∃ u : (layerField ℓ E b)ˣ,
      (∀ φ : layerField ℓ E b →+* ℂ, ‖φ (u : layerField ℓ E b)‖ = 1) ∧
      (∀ {C : ClosurePlace} {v : FinPlace (layerField ℓ E b)},
        IsPlaceOver C v → C.valuation (p : Ω) = 1 →
          v.valuation (layerField ℓ E b) (u : layerField ℓ E b) = 1) ∧
      (∃ a : ℕ, -((w.valuation (layerField ℓ E b)
        (u : layerField ℓ E b)).log : ℤ) = floorDiff c (a • x)) := by
  obtain ⟨J, hJ⟩ := exists_isJacobiFamily hB c
  have hJb : IsJacobiFamily p B c (ℓ ^ b) J := hJ (ℓ ^ b) hpM
  refine ⟨jacobiLayerUnit E b hJb hx, norm_jacobiLayerUnit E b hJb hx, ?_, ?_⟩
  · intro C v hCv hpC
    exact valuation_jacobiLayerUnit_eq_one E b hJb hx hCv hpC
  · exact neg_log_valuation_jacobiLayerUnit_of_degree_one
      E b hJb hB hx hA hAw hram hinertia

end New.OddPart

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal

variable {p c : ℕ} [hp : Fact p.Prime] {B : ClosurePlace}

/-- Unit producer with the exact anchored Jacobi coefficient at a degree-one
base place. -/
lemma exists_jacobiLayerUnit_norm_valuation_and_base_order
    {ℓ : ℕ} [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [Algebra E Ω] (b : ℕ)
    (hB : B.valuation (p : Ω) < 1) (hpM : p ≡ 1 [MOD ℓ ^ b])
    {x : QZ} (hx : (ℓ ^ b) • x = 0)
    {w : FinPlace (layerField ℓ E b)}
    (hA : IsPlaceOver B (ratPlace hp.out)) (hAw : IsPlaceOver B w)
    (hram : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (hinertia : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1) :
    ∃ u : (layerField ℓ E b)ˣ,
      (∀ φ : layerField ℓ E b →+* ℂ, ‖φ (u : layerField ℓ E b)‖ = 1) ∧
      (∀ {C : ClosurePlace} {v : FinPlace (layerField ℓ E b)},
        IsPlaceOver C v → C.valuation (p : Ω) = 1 →
          v.valuation (layerField ℓ E b) (u : layerField ℓ E b) = 1) ∧
      -((w.valuation (layerField ℓ E b)
        (u : layerField ℓ E b)).log : ℤ) = floorDiff c x := by
  obtain ⟨J, hJ⟩ := exists_isJacobiFamily hB c
  have hJb : IsJacobiFamily p B c (ℓ ^ b) J := hJ (ℓ ^ b) hpM
  refine ⟨jacobiLayerUnit E b hJb hx, norm_jacobiLayerUnit E b hJb hx, ?_, ?_⟩
  · intro C v hCv hpC
    exact valuation_jacobiLayerUnit_eq_one E b hJb hx hCv hpC
  · exact neg_log_valuation_jacobiLayerUnit_at_base
      E b hJb hx hA hAw hram hinertia

end New.OddPart

#print axioms New.OddPart.exists_jacobiLayerUnit_norm_valuation_and_base_order

#print axioms New.OddPart.exists_jacobiLayerUnit_norm_valuation_and_degree_one_orders
