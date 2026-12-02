import JacobiLayerSelectedValuation

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

/-- An explicit nonzero odd Stickelberger coefficient at level eight. -/
lemma floorDiff_two_mk_eighth : floorDiff 2 (QZ.mk (1 / 8 : ℚ)) = -1 := by
  have hneg : -QZ.mk (1 / 8 : ℚ) = QZ.mk (-(1 / 8)) := by
    exact (map_neg QZ.mk (1 / 8)).symm
  simp only [floorDiff, hneg, QZ.fracRep_mk]
  norm_num [Int.fract]

lemma eight_nsmul_mk_eighth : (8 : ℕ) • QZ.mk (1 / 8 : ℚ) = 0 := by
  rw [← map_nsmul]
  rw [show (8 : ℕ) • (1 / 8 : ℚ) = 1 by norm_num]
  change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) 1 = 0
  exact (QuotientAddGroup.eq_zero_iff (1 : ℚ)).2 (AddSubgroup.mem_zmultiples 1)

/-- At level eight, the constructed actual layer unit has selected order `-1`
at the base place, subject to the displayed splitting and modulus hypotheses. -/
lemma exists_jacobiLayerUnit_levelEight_order_neg_one
    {p : ℕ} [hp : Fact p.Prime] {B : ClosurePlace}
    (E : Type) [Field E] [NumberField E] [Algebra E Ω]
    (hB : B.valuation (p : Ω) < 1) (hpM : p ≡ 1 [MOD 2 ^ 3])
    {w : FinPlace (layerField 2 E 3)}
    (hA : IsPlaceOver B (ratPlace hp.out)) (hAw : IsPlaceOver B w)
    (hram : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (hinertia : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1) :
    ∃ u : (layerField 2 E 3)ˣ,
      (∀ φ : layerField 2 E 3 →+* ℂ, ‖φ (u : layerField 2 E 3)‖ = 1) ∧
      (∀ {C : ClosurePlace} {v : FinPlace (layerField 2 E 3)},
        IsPlaceOver C v → C.valuation (p : Ω) = 1 →
          v.valuation (layerField 2 E 3) (u : layerField 2 E 3) = 1) ∧
      -((w.valuation (layerField 2 E 3)
        (u : layerField 2 E 3)).log : ℤ) = -1 := by
  have hx : (2 ^ 3 : ℕ) • QZ.mk (1 / 8 : ℚ) = 0 := by
    simpa using eight_nsmul_mk_eighth
  obtain ⟨u, hnorm, haway, horder⟩ :=
    exists_jacobiLayerUnit_norm_valuation_and_base_order
      (ℓ := 2) (c := 2) E 3 hB hpM hx hA hAw hram hinertia
  exact ⟨u, hnorm, haway, horder.trans floorDiff_two_mk_eighth⟩

end New.OddPart

#print axioms New.OddPart.exists_jacobiLayerUnit_levelEight_order_neg_one

#print axioms New.OddPart.floorDiff_two_mk_eighth
#print axioms New.OddPart.eight_nsmul_mk_eighth
