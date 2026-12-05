import DedekindZetaZeroFree.LFunctions.Hecke.PoleClearedQuadraticFactorization
import DedekindZetaZeroFree.LFunctions.Dedekind.GammaFactors
import DedekindZetaZeroFree.LFunctions.Dedekind.IdealNormSeries
import AnalyticInterface

/-! Standalone consolidation of the five proof modules and their audit. -/


/-! ===== Compatibility.lean ===== -/

/-!
Bounded compatibility checks for the CM pole-cleared quadratic factorization.
No quadratic factorization is assumed or proved here.
-/

open scoped NumberField

namespace ElkiesTotallyRealCompatibility

noncomputable section

open NumberField

/-- A number field cannot be both totally real and totally complex. -/
theorem not_totallyComplex_of_totallyReal
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcomplex : NumberField.IsTotallyComplex F) : False := by
  letI : NumberField.IsTotallyComplex F := hcomplex
  obtain v : InfinitePlace F := Classical.choice (inferInstance : Nonempty (InfinitePlace F))
  exact (InfinitePlace.not_isReal_iff_isComplex.mpr
    (NumberField.IsTotallyComplex.isComplex v)) (NumberField.IsTotallyReal.isReal v)

/-- The old completion-scaling identity does not itself need a CM hypothesis:
when both fields are totally real, its complex-place hypothesis is `0 = 2 * 0`. -/
theorem heckeCompletionFactor_scaling_of_totallyReal
    (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal E]
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥) :
    ∀ s : ℂ, DedekindZetaZeroFree.LargeSieve.heckeCompletionFactor E ⊤ s =
      Complex.exp ((DedekindZetaZeroFree.LargeSieve.heckeCompletionLogScale F E f : ℂ) * s) *
        DedekindZetaZeroFree.LargeSieve.heckeCompletionFactor F ⊤ s *
        DedekindZetaZeroFree.LargeSieve.heckeCompletionFactor F f s := by
  apply DedekindZetaZeroFree.LargeSieve.heckeCompletionFactor_scaling F E f hf
  simp

/-- Exact normalization comparison. The CM pole-cleared factor omits the
real-place factor present in the completed Dedekind zeta function. -/
theorem zetaGammaFactor_eq_realPlaces_mul_heckeCompletionFactor
    (F : Type) [Field F] [NumberField F] (s : ℂ) :
    DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor F s =
      Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces F *
        DedekindZetaZeroFree.LargeSieve.heckeCompletionFactor F ⊤ s := by
  simp only [DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor,
    DedekindZetaZeroFree.LargeSieve.heckeCompletionFactor,
    Ideal.absNorm_top, Nat.cast_one, mul_one]
  ring

end

end ElkiesTotallyRealCompatibility

#check @DedekindZetaZeroFree.LargeSieve.poleClearedHecke_factorization
#print axioms DedekindZetaZeroFree.LargeSieve.poleClearedHecke_factorization
#print axioms ElkiesTotallyRealCompatibility.not_totallyComplex_of_totallyReal
#print axioms ElkiesTotallyRealCompatibility.heckeCompletionFactor_scaling_of_totallyReal
#print axioms ElkiesTotallyRealCompatibility.zetaGammaFactor_eq_realPlaces_mul_heckeCompletionFactor


/-! ===== RationalCounterexample.lean ===== -/

/-! A concrete totally real counterexample to identifying the old CM
`heckeCompletionFactor` with the completed Dedekind gamma factor. -/

open scoped NumberField

namespace ElkiesTotallyRealCompatibility

noncomputable section

open DedekindZetaZeroFree

lemma nrRealPlaces_rat : NumberField.InfinitePlace.nrRealPlaces ℚ = 1 :=
  NumberField.InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one (by simp)

lemma nrComplexPlaces_rat : NumberField.InfinitePlace.nrComplexPlaces ℚ = 0 := by
  simp

lemma gammaReal_two : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
  rw [Complex.Gammaℝ_def]
  norm_num [Complex.Gamma_one, Complex.cpow_neg_one]

lemma heckeCompletionFactor_rat_top_two :
    LargeSieve.heckeCompletionFactor ℚ ⊤ 2 = 1 := by
  norm_num [LargeSieve.heckeCompletionFactor, nrComplexPlaces_rat]

lemma zetaGammaFactor_rat_two :
    AbelianQuotient.zetaGammaFactor ℚ 2 = (Real.pi : ℂ)⁻¹ := by
  rw [zetaGammaFactor_eq_realPlaces_mul_heckeCompletionFactor,
    nrRealPlaces_rat, pow_one, gammaReal_two, heckeCompletionFactor_rat_top_two,
    mul_one]

lemma zetaGammaFactor_rat_two_ne_heckeCompletionFactor :
    AbelianQuotient.zetaGammaFactor ℚ 2 ≠ LargeSieve.heckeCompletionFactor ℚ ⊤ 2 := by
  rw [zetaGammaFactor_rat_two, heckeCompletionFactor_rat_top_two]
  intro h
  have hp : (Real.pi : ℂ) ≠ 1 := by
    exact_mod_cast (show Real.pi ≠ 1 by linarith [Real.pi_gt_three])
  exact hp (inv_eq_one.mp h)

end

end ElkiesTotallyRealCompatibility

#print axioms ElkiesTotallyRealCompatibility.gammaReal_two
#print axioms ElkiesTotallyRealCompatibility.heckeCompletionFactor_rat_top_two
#print axioms ElkiesTotallyRealCompatibility.zetaGammaFactor_rat_two
#print axioms ElkiesTotallyRealCompatibility.zetaGammaFactor_rat_two_ne_heckeCompletionFactor


/-! ===== WitnessNormalization.lean ===== -/

/-! General (non-CM) normalization formulas for the old principal witness.
These identify the old `U` with a completed raw Dedekind zeta on `Re s > 1`.
They neither construct a totally real witness nor prove quadratic factorization. -/

open scoped NumberField

namespace ElkiesTotallyRealCompatibility

noncomputable section

open NumberField DedekindZetaZeroFree

/-- The old unit principal Hecke series is the raw Dedekind zeta series. -/
theorem principal_idealHeckeL_eq_dedekindZeta
    (F : Type) [Field F] [NumberField F] (s : ℂ) (hs : 1 < s.re) :
    LargeSieve.idealHeckeL (LargeSieve.principalUnitRayCharacter F) s =
      NumberField.dedekindZeta F s := by
  have hsum : (∑' I : Ideal (𝓞 F),
      LargeSieve.principalUnitRayCharacter F I * (Ideal.absNorm I : ℂ) ^ (-s)) =
      ∑' I : Ideal (𝓞 F), Odlyzko.idealInverseNormPower F s I := by
    refine tsum_congr (fun I => ?_)
    by_cases hI : I = ⊥
    · simp [LargeSieve.principalUnitRayCharacter, hI,
        Odlyzko.idealInverseNormPower]
    · rw [LargeSieve.principalUnitRayCharacter_apply, if_neg hI, one_mul,
        Odlyzko.idealInverseNormPower_of_ne_zero F s hI]
  rw [LargeSieve.idealHeckeL, hsum,
    (Odlyzko.hasSum_idealInverseNormPower F hs).tsum_eq]

/-- Valid for every number field and every supplied principal witness; there is no
`IsTotallyComplex` premise. The real-place gamma correction is still the one
proved in `zetaGammaFactor_eq_realPlaces_mul_heckeCompletionFactor`. -/
theorem principalWitness_U_eq_completed_dedekindZeta
    (F : Type) [Field F] [NumberField F]
    (pF : LargeSieve.PrincipalHeckeWitness (LargeSieve.principalUnitRayCharacter F))
    (s : ℂ) (hs : 1 < s.re) :
    pF.U s = s * (s - 1) *
      LargeSieve.heckeCompletionFactor F ⊤ s * NumberField.dedekindZeta F s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hseries : pF.Λ s = LargeSieve.heckeCompletionFactor F ⊤ s *
      LargeSieve.idealHeckeL (LargeSieve.principalUnitRayCharacter F) s := by
    refine HasSum.unique (pF.hasSum s hs) ?_
    exact ((LargeSieve.principal_idealHeckeL_absolute_euler_product F s hs).1.hasSum).mul_left _
  rw [pF.poleClearing s hs0 hs1, hseries,
    principal_idealHeckeL_eq_dedekindZeta F s hs]
  ring

end

end ElkiesTotallyRealCompatibility

#check @ElkiesTotallyRealCompatibility.principalWitness_U_eq_completed_dedekindZeta
#print axioms ElkiesTotallyRealCompatibility.principal_idealHeckeL_eq_dedekindZeta
#print axioms ElkiesTotallyRealCompatibility.principalWitness_U_eq_completed_dedekindZeta


/-! ===== EntireBridge.lean ===== -/

/-!
Exact conversion from the old principal-witness codomain to the existing
`ElkiesAnalyticInterface.P` (definitionally `New.entireRayHeckeL`).
The imported `AnalyticInterface.olean` is an existing cached 4.36 artifact;
the two declarations below are freshly compiled in this member's output.
-/

open scoped NumberField

namespace ElkiesTotallyRealCompatibility

noncomputable section

open NumberField DedekindZetaZeroFree

/-- The old `U` is not the new entire continuation: on the convergence half-plane
it has the additional factor `s * heckeCompletionFactor`. -/
theorem principalWitness_U_eq_s_mul_completion_mul_entireRayHeckeL
    (F : Type) [Field F] [NumberField F]
    (pF : LargeSieve.PrincipalHeckeWitness (LargeSieve.principalUnitRayCharacter F))
    (s : ℂ) (hs : 1 < s.re) :
    pF.U s = s * LargeSieve.heckeCompletionFactor F ⊤ s *
      ElkiesAnalyticInterface.P F s := by
  rw [principalWitness_U_eq_completed_dedekindZeta F pF s hs,
    ElkiesAnalyticInterface.P_series hs]
  ring

/-- Written with the completed-Dedekind normalization used by
`ElkiesAnalyticInterface`, the missing real-place gamma power appears as an inverse. -/
theorem principalWitness_U_eq_s_mul_realGamma_inv_mul_zetaGamma_mul_entireRayHeckeL
    (F : Type) [Field F] [NumberField F]
    (pF : LargeSieve.PrincipalHeckeWitness (LargeSieve.principalUnitRayCharacter F))
    (s : ℂ) (hs : 1 < s.re) :
    pF.U s = s * (Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces F)⁻¹ *
      AbelianQuotient.zetaGammaFactor F s * ElkiesAnalyticInterface.P F s := by
  have hγ : Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces F ≠ 0 :=
    pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos (lt_trans zero_lt_one hs))
  rw [principalWitness_U_eq_s_mul_completion_mul_entireRayHeckeL F pF s hs,
    zetaGammaFactor_eq_realPlaces_mul_heckeCompletionFactor]
  field_simp
  <;> ring

end

end ElkiesTotallyRealCompatibility

#check @ElkiesTotallyRealCompatibility.principalWitness_U_eq_s_mul_completion_mul_entireRayHeckeL
#check @ElkiesTotallyRealCompatibility.principalWitness_U_eq_s_mul_realGamma_inv_mul_zetaGamma_mul_entireRayHeckeL
#print axioms ElkiesAnalyticInterface.P_series
#print axioms ElkiesTotallyRealCompatibility.principalWitness_U_eq_s_mul_completion_mul_entireRayHeckeL
#print axioms ElkiesTotallyRealCompatibility.principalWitness_U_eq_s_mul_realGamma_inv_mul_zetaGamma_mul_entireRayHeckeL


/-! ===== CharacterBridge.lean ===== -/

/-! Generic nonprincipal-character normalization bridge between the old CM
witness vocabulary and `New.entireRayHeckeL`. No quadratic extension or CM
assumption occurs in the statement; witness *existence* is not supplied here. -/

open scoped NumberField

namespace ElkiesTotallyRealCompatibility

noncomputable section

open NumberField DedekindZetaZeroFree

/-- On the convergence half-plane, a supplied nonprincipal old completed witness
is the old completion factor times the existing entire Hecke continuation.
The two APIs use the same `RayClassCharacter` object, so there is no hidden
character identification hypothesis. -/
theorem entireWitness_Lambda_eq_completion_mul_entireRayHeckeL_of_nonprincipal
    {F : Type} [Field F] [NumberField F] {f : Ideal (𝓞 F)} (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (hn : ¬ η.IsPrincipal)
    (w : LargeSieve.EntireHeckeWitness η) (s : ℂ) (hs : 1 < s.re) :
    w.Λ s = LargeSieve.heckeCompletionFactor F f s * New.entireRayHeckeL F η s := by
  have hη : ∀ I : Ideal (𝓞 F), ‖η I‖ ≤ 1 := New.norm_rayClassChar_le_one F hf η
  have hseries : w.Λ s = LargeSieve.heckeCompletionFactor F f s *
      LargeSieve.idealHeckeL η s := by
    refine HasSum.unique (w.hasSum s hs) ?_
    exact ((LargeSieve.idealHeckeL_summable η s hf hη hs).hasSum).mul_left _
  obtain ⟨L, hLent, -⟩ := New.exists_entire_rayHeckeL_ne_zero_of_re_gt F hf η
  have hcanonical : New.entireRayHeckeL F η = L :=
    New.entireRayHeckeL_eq_of_isEntireRayHeckeL hLent
  rw [hseries, hcanonical, hLent.2 s hs, if_neg hn, one_mul]
  rfl

end

end ElkiesTotallyRealCompatibility

#check @ElkiesTotallyRealCompatibility.entireWitness_Lambda_eq_completion_mul_entireRayHeckeL_of_nonprincipal
#print axioms ElkiesTotallyRealCompatibility.entireWitness_Lambda_eq_completion_mul_entireRayHeckeL_of_nonprincipal


/-! ===== Audit.lean ===== -/

/-! Aggregate signature and axiom receipt for the bounded compatibility work. -/

#check @DedekindZetaZeroFree.LargeSieve.poleClearedHecke_factorization
#check @DedekindZetaZeroFree.LargeSieve.exists_principalUnitHeckeWitness
#check @DedekindZetaZeroFree.LargeSieve.exists_entireHeckeWitness
#check @New.exists_entire_rayHeckeL_ne_zero_of_re_gt

#print axioms DedekindZetaZeroFree.LargeSieve.poleClearedHecke_factorization
#print axioms DedekindZetaZeroFree.LargeSieve.exists_principalUnitHeckeWitness
#print axioms DedekindZetaZeroFree.LargeSieve.exists_entireHeckeWitness
#print axioms New.exists_entire_rayHeckeL_ne_zero_of_re_gt
#print axioms ElkiesAnalyticInterface.P_series

#print axioms ElkiesTotallyRealCompatibility.not_totallyComplex_of_totallyReal
#print axioms ElkiesTotallyRealCompatibility.heckeCompletionFactor_scaling_of_totallyReal
#print axioms ElkiesTotallyRealCompatibility.zetaGammaFactor_eq_realPlaces_mul_heckeCompletionFactor
#print axioms ElkiesTotallyRealCompatibility.principal_idealHeckeL_eq_dedekindZeta
#print axioms ElkiesTotallyRealCompatibility.principalWitness_U_eq_completed_dedekindZeta
#print axioms ElkiesTotallyRealCompatibility.principalWitness_U_eq_s_mul_completion_mul_entireRayHeckeL
#print axioms ElkiesTotallyRealCompatibility.principalWitness_U_eq_s_mul_realGamma_inv_mul_zetaGamma_mul_entireRayHeckeL
#print axioms ElkiesTotallyRealCompatibility.entireWitness_Lambda_eq_completion_mul_entireRayHeckeL_of_nonprincipal
#print axioms ElkiesTotallyRealCompatibility.zetaGammaFactor_rat_two
#print axioms ElkiesTotallyRealCompatibility.zetaGammaFactor_rat_two_ne_heckeCompletionFactor
