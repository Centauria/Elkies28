/-
Copyright: draft contributed to the Elkies-28 rank project.
-/
import BKLocalConstants
import NormalDescent

/-!
# Linking the compiled Brumer–Kramer constants to the descent Selmer object

`BKLocalConstants.lean` compiles the local BK data of `E28` for the audited model `elk28`.
`NormalDescent.lean` bounds the rank of `E28` by the `𝔽₂`-dimension of the closed
Kummer/Selmer approximation attached to the *normalized* model `e28Normal`.  This file

* checks that the two models agree on `Δ` (`Δ_agrees`), so the local data compiled in
  `BKLocalConstants.lean` really is the local data of the curve used there;
* instantiates the BK template at the actual object
  `Additive (e28Normal.selmerGroupA (𝓞 ℚ) (e28Normal.badPrimes (𝓞 ℚ)))`, transported to a
  plain natural number `selDim` carrying the `ZMod 2`-module structure
  `ElkiesDescent.selmerZMod2Module`.
-/

open WeierstrassCurve EllipticCurveRank NumberField

namespace ElkiesBK

/-- The two transcriptions of `E28` (this file's `elk28` and `LowerBoundLocal`'s
`EllipticCurveRank.WeierstrassCurve.elkies28`) are the same curve. -/
theorem elk28_eq : elk28 = EllipticCurveRank.WeierstrassCurve.elkies28 := by
  ext <;> simp [elk28, a4, a6, EllipticCurveRank.WeierstrassCurve.elkies28]

/-- In particular they have the same discriminant, so `ΔZ` is `|Δ(E28)|` for the curve
handled by `NormalDescent`. -/
theorem Δ_agrees : elk28.Δ = EllipticCurveRank.WeierstrassCurve.elkies28.Δ := by
  rw [elk28_eq]

/-- The closed Selmer approximation of `NormalDescent`, as a plain natural number
(`𝔽₂`-dimension with the module structure `ElkiesDescent.selmerZMod2Module`). -/
noncomputable def selDim : ℕ :=
  letI : Module (ZMod 2)
      (Additive (ElkiesDescent.e28Normal.selmerGroupA (𝓞 ℚ)
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)))) :=
    ElkiesDescent.selmerZMod2Module (W := ElkiesDescent.e28Normal) (R := (𝓞 ℚ))
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
  Module.finrank (ZMod 2)
    (Additive (ElkiesDescent.e28Normal.selmerGroupA (𝓞 ℚ)
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))))

/-- **BK fed into the descent Selmer group.**  Given the Brumer–Kramer inequality at the
compiled local constants (`u = 2`, `n = 6`) for the closed Selmer approximation of
`NormalDescent`, and the class-group 2-rank bound `g ≤ 20`, that dimension is at most `28`. -/
theorem normalSelmer_finrank_le_28 (g : ℕ)
    (hBK : BrumerKramerInput selDim g (uConst Δint) (nConst badData)) (hg : g ≤ 20) :
    selDim ≤ 28 :=
  dimSel_le_28 hBK hg

/-- **The upper half of `rank E28(ℚ) ≤ 28`.**  The compiled descent bound
`rank_elkies28_le_normalSelmer` composed with the BK step.  The only remaining inputs are
`BrumerKramerInput` at `u = 2`, `n = 6`, the class-group bound `g ≤ 20`, and the
identification of `selDim` with `dim_{𝔽₂} Sel₂(E28/ℚ)`. -/
theorem rank_elkies28_le_28 (g : ℕ)
    (hBK : BrumerKramerInput selDim g (uConst Δint) (nConst badData)) (hg : g ≤ 20) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28).Point ≤ 28 :=
  le_trans ElkiesDescent.rank_elkies28_le_normalSelmer (normalSelmer_finrank_le_28 g hBK hg)

/-- **The target shape**, `finrank ℤ E28.Point = 28`, obtained by combining

* the compiled lower bound `OMA.solution : 28 ≤ finrank ℤ elkies28.Point`
  (`LowerBoundLocal.lean`, axioms `propext, Classical.choice, Quot.sound`, no `sorry`), with
* the bound `rank_elkies28_le_28` above.

The hypotheses are *exactly* `BrumerKramerInput selDim g (uConst Δint) (nConst badData)`
(the Brumer–Kramer inequality read on the closed Selmer approximation) and `g ≤ 20` (the
class-group relation-matrix bound).  Nothing else is assumed. -/
theorem rank_elkies28_eq_28 (g : ℕ)
    (hBK : BrumerKramerInput selDim g (uConst Δint) (nConst badData)) (hg : g ≤ 20) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28).Point = 28 :=
  le_antisymm (rank_elkies28_le_28 g hBK hg) OMA.solution

#print axioms elk28_eq
#print axioms Δ_agrees
#print axioms normalSelmer_finrank_le_28
#print axioms rank_elkies28_le_28
#print axioms rank_elkies28_eq_28

end ElkiesBK
