import JacobiLayerSelectedValuation

/-! Consequences of degree-one splitting in a cyclotomic layer. -/

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal

variable {p : ℕ} [hp : Fact p.Prime]

/-- A degree-one place of `E(μ_(ℓ^b))` forces the residue characteristic to be
one modulo `ℓ^b`, provided that modulus is a unit at the chosen closure place. -/
lemma modEq_one_of_layer_degree_one
    {ℓ : ℕ} [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [Algebra E Ω] (b : ℕ)
    {A : ClosurePlace} {w : FinPlace (layerField ℓ E b)}
    (hA : IsPlaceOver A (ratPlace hp.out)) (hAw : IsPlaceOver A w)
    (hram : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (hinertia : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1)
    (hM : A.valuation ((ℓ ^ b : ℕ) : Ω) = 1) :
    p ≡ 1 [MOD ℓ ^ b] := by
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
  have hroot (ζ : Ω) (hζ : ζ ^ (ℓ ^ b) = 1) : ζ ∈ layerField ℓ E b := by
    change ∀ σ : layerKer ℓ E b, σ • ζ = ζ
    intro σ
    let τ : Gal(Ω/ℚ) := σ.1.restrictScalars ℚ
    have hcharE : cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ b) σ.1 = 1 := σ.2
    have hcharQ : cyclotomicCharMod Ω (ℓ ^ b) τ = 1 := by
      exact (cyclotomicCharMod_eq_of_equivariant (j := RingHom.id Ω)
        (g := τ) (g' := σ.1) (fun _ ↦ rfl)).trans hcharE
    change τ • ζ = ζ
    rw [smul_eq_pow_cyclotomicCharMod τ hζ, hcharQ]
    change ζ ^ (1 : ZMod (ℓ ^ b)).val = ζ
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hζ, pow_one]
  have hfix (g : Gal(Ω/ℚ)) (hg : g ∈ decompGroup Gal(Ω/ℚ) A)
      (ζ : Ω) (hζ : ζ ^ (ℓ ^ b) = 1) : g • ζ = ζ := by
    have hgU := hdecomp hg
    apply (_root_.mem_fixingSubgroup_iff Gal(Ω/ℚ)).mp hgU ζ
    exact ⟨⟨ζ, hroot ζ hζ⟩, rfl⟩
  obtain ⟨g, hg⟩ := hA.exists_isFrob Gal(Ω/ℚ)
  have hgp : IsFrob A p g := by simpa [q_ratPlace] using hg
  have hgker : g ∈ (cyclotomicCharMod Ω (ℓ ^ b)).ker := by
    rw [MonoidHom.mem_ker, cyclotomicCharMod_eq_one_iff]
    intro y hy
    have hy_pow : (y.toMul : Ω) ^ (ℓ ^ b) = 1 := by
      have h1 : (y.toMul : Ωˣ) ^ (ℓ ^ b) = 1 := by
        have hz : Additive.ofMul (y.toMul ^ (ℓ ^ b)) = 0 := by
          simpa [ofMul_pow] using hy
        exact ofMul_eq_zero.1 hz
      exact congrArg Units.val h1
    ext
    exact hfix g hgp.mem_decompGroup (y.toMul : Ω) hy_pow
  exact (hgp.mem_ker_cyclotomicCharMod_iff hM).1 hgker

end New.OddPart

#print axioms New.OddPart.modEq_one_of_layer_degree_one

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal

variable {p c : ℕ} [hp : Fact p.Prime] {B : ClosurePlace}

/-- Degree-one splitting supplies both the modulus congruence and the selected
prime normalization needed to construct a Jacobi-layer unit with explicit orders. -/
lemma exists_jacobiLayerUnit_of_layer_degree_one
    {ℓ : ℕ} [New.ThePrime ℓ]
    (E : Type) [Field E] [NumberField E] [Algebra E Ω] (b : ℕ)
    (hB : B.valuation (p : Ω) < 1)
    {x : QZ} (hx : (ℓ ^ b) • x = 0)
    {A : ClosurePlace} {w : FinPlace (layerField ℓ E b)}
    (hA : IsPlaceOver A (ratPlace hp.out)) (hAw : IsPlaceOver A w)
    (hram : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (hinertia : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1)
    (hM : A.valuation ((ℓ ^ b : ℕ) : Ω) = 1) :
    ∃ u : (layerField ℓ E b)ˣ,
      (∀ φ : layerField ℓ E b →+* ℂ, ‖φ (u : layerField ℓ E b)‖ = 1) ∧
      (∀ {C : ClosurePlace} {v : FinPlace (layerField ℓ E b)},
        IsPlaceOver C v → C.valuation (p : Ω) = 1 →
          v.valuation (layerField ℓ E b) (u : layerField ℓ E b) = 1) ∧
      (∃ a : ℕ, -((w.valuation (layerField ℓ E b)
        (u : layerField ℓ E b)).log : ℤ) = floorDiff c (a • x)) := by
  have hpM : p ≡ 1 [MOD ℓ ^ b] :=
    modEq_one_of_layer_degree_one E b hA hAw hram hinertia hM
  exact exists_jacobiLayerUnit_norm_valuation_and_degree_one_orders
    E b hB hpM hx hA hAw hram hinertia

end New.OddPart

#print axioms New.OddPart.exists_jacobiLayerUnit_of_layer_degree_one
