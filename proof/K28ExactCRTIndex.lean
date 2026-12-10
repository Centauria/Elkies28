import K28ExactGlobalIndex
import K28PrimitiveRowIndex
import K28Audit.AxiomCheck

/-!
# Assembly of an exact primitive relation with an independently checked CRT quotient.

There are no literal arithmetic inputs in this file: its explicit hypotheses are
precisely the primitive relation and the exact, independently reconstructed CRT
quotient. It supplies no numerical certificate by itself.
-/
namespace Elkies28.K28ExactCRTIndex

open K28IntegralKernelObstruction K28ModFourConsequence
open K28SelectedRowLattice K28PrimitiveRowIndex

noncomputable section

/-- `gcd(d, entries of c) = 1` plus an exact relation gives the full quotient
index dividing `det B / d`. -/
theorem fullMatrix_card_dvd_det_div_denom
    (s : Fin 92638 → Fin 149155) (r : Fin 149155)
    {c : OrdinaryCoordinates} {d : ℤ}
    (hB : (selectedMatrix s).det ≠ 0)
    (hrel : c ᵥ* selectedMatrix s = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ,
      u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d) :
    Nat.card Presented ∣ (selectedMatrix s).det.natAbs / d.natAbs := by
  have hdiv := natCard_fullMatrixRelations_mul_natAbs_dvd_selected_det
    s r c hB hrel hprimitive hd
  exact (Nat.mul_dvd_mul_iff_right (by positivity)).mp hdiv

/-- The exact signed matrix primitive/CRT certificate makes the row quotient
finite and identifies it. Requires the instance from the mod-four certificate;
not a native_decide computation. -/
theorem presented_card_exact
    (s : Fin 92638 → Fin 149155) (r : Fin 149155)
    (free : Fin 20 → Fin 92638)
    {c : OrdinaryCoordinates} {d : ℤ}
    (hB : (selectedMatrix s).det ≠ 0)
    (hrel : c ᵥ* selectedMatrix s = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ,
      u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free)
    (hliteralmod4 : Checked FullData.A free W)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hCRT : (selectedMatrix s).det.natAbs / d.natAbs = 2 ^ 20) :
    Nat.card Presented = 2 ^ 20 := by
  haveI : Finite Presented := presentedFinite free W hsep hliteralmod4
  apply K28ExactGlobalIndex.presented_card_of_index_dvd free W hsep hliteralmod4 hRank
  have h := fullMatrix_card_dvd_det_div_denom s r hB hrel hprimitive hd
  rw [hCRT] at h
  exact h

assert_axioms_only fullMatrix_card_dvd_det_div_denom presented_card_exact

end
end Elkies28.K28ExactCRTIndex