import IdealDivisorBridge
import New.Congruences.BrumerStark.DivisorAction
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RepresentationTheory.Basic

/-!
# Transport of the stable divisor action to nonzero fractional ideals

The action is transported along the already checked canonical ideal/divisor equivalence.
No stability is asserted without the source `StablePrimes` hypothesis.
-/

noncomputable section

open IsDedekindDomain NumberField

namespace DKSW.IdealDivisorBridge

section DivisorTransport

variable {H : Type*} [Field H] [NumberField H]
  (T : Set (HeightOneSpectrum (𝓞 H)))
  {G : Type*} [Group G] [MulSemiringAction G H] [New.BrumerStark.StablePrimes G T]

/-- The source divisor action restricted to divisors away from `T`. -/
noncomputable def divActOff (g : G) :
    New.BrumerStark.divisorsOff H T →+ New.BrumerStark.divisorsOff H T where
  toFun d := ⟨New.BrumerStark.divAct g d.1,
    New.BrumerStark.divAct_mem_divisorsOff T g d.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The transported additive action on genuine nonzero fractional ideals away from `T`. -/
noncomputable def fractionalIdealDivAct (g : G) :
    fractionalIdealsOff (R := 𝓞 H) (K := H) T →+
      fractionalIdealsOff (R := 𝓞 H) (K := H) T :=
  (idealDivisorOffEquiv H T).symm.toAddMonoidHom.comp
    ((divActOff T g).comp (idealDivisorOffEquiv H T).toAddMonoidHom)

@[simp] lemma idealDivisorOff_fractionalIdealDivAct (g : G)
    (I : fractionalIdealsOff (R := 𝓞 H) (K := H) T) :
    idealDivisorOff H T (fractionalIdealDivAct T g I) =
      divActOff T g (idealDivisorOff H T I) := by
  change (idealDivisorOffEquiv H T)
    ((idealDivisorOffEquiv H T).symm
      (divActOff T g ((idealDivisorOffEquiv H T) I))) = _
  exact (idealDivisorOffEquiv H T).apply_symm_apply _

/-- The transported action sends a source principal ideal-divisor to a source principal
ideal-divisor. This is principal-ideal stability, not merely stability of signed divisors. -/
theorem fractionalIdealDivAct_mem_principalIdealDivisors (g : G)
    {I : fractionalIdealsOff (R := 𝓞 H) (K := H) T}
    (hI : I ∈ principalIdealDivisors H T) :
    fractionalIdealDivAct T g I ∈ principalIdealDivisors H T := by
  change idealDivisorOff H T (fractionalIdealDivAct T g I) ∈
    New.BrumerStark.principalDivisors H T
  rw [idealDivisorOff_fractionalIdealDivAct]
  obtain ⟨q, hq⟩ := New.BrumerStark.divAct_mem_principalDivisors T g
    ⟨idealDivisorOff H T I, hI⟩
  have hqmem : (q : New.BrumerStark.divisorsOff H T) ∈
      New.BrumerStark.principalDivisors H T := q.property
  have heq : (q : New.BrumerStark.divisorsOff H T) =
      divActOff T g (idealDivisorOff H T I) := Subtype.ext hq
  rwa [← heq]

omit [NumberField H] in
lemma divActOff_one (d : New.BrumerStark.divisorsOff H T) :
    divActOff T (1 : G) d = d := by
  apply Subtype.ext
  ext w
  change New.BrumerStark.divAct (1 : G) d.1 w = d.1 w
  simpa only [New.BrumerStark.primeAct_one] using
    New.BrumerStark.divAct_apply (1 : G) d.1 w

omit [NumberField H] in
lemma divActOff_mul (g h : G) (d : New.BrumerStark.divisorsOff H T) :
    divActOff T (g * h) d = divActOff T g (divActOff T h d) := by
  apply Subtype.ext
  ext w
  obtain ⟨v, rfl⟩ := (New.BrumerStark.primeAct (H := H) (g * h)).surjective w
  change New.BrumerStark.divAct (g * h) d.1
    (New.BrumerStark.primeAct (g * h) v) =
      New.BrumerStark.divAct g (New.BrumerStark.divAct h d.1)
        (New.BrumerStark.primeAct (g * h) v)
  rw [New.BrumerStark.divAct_apply, New.BrumerStark.primeAct_mul,
    New.BrumerStark.divAct_apply, New.BrumerStark.divAct_apply]

lemma fractionalIdealDivAct_one (I : fractionalIdealsOff (R := 𝓞 H) (K := H) T) :
    fractionalIdealDivAct T (1 : G) I = I := by
  apply (idealDivisorOffEquiv H T).injective
  change idealDivisorOff H T (fractionalIdealDivAct T (1 : G) I) = idealDivisorOff H T I
  rw [idealDivisorOff_fractionalIdealDivAct, divActOff_one]

lemma fractionalIdealDivAct_mul (g h : G)
    (I : fractionalIdealsOff (R := 𝓞 H) (K := H) T) :
    fractionalIdealDivAct T (g * h) I =
      fractionalIdealDivAct T g (fractionalIdealDivAct T h I) := by
  apply (idealDivisorOffEquiv H T).injective
  change idealDivisorOff H T (fractionalIdealDivAct T (g * h) I) =
    idealDivisorOff H T (fractionalIdealDivAct T g (fractionalIdealDivAct T h I))
  rw [idealDivisorOff_fractionalIdealDivAct, idealDivisorOff_fractionalIdealDivAct,
    idealDivisorOff_fractionalIdealDivAct, divActOff_mul]

end DivisorTransport

section GroupAlgebra

variable {H : Type*} [Field H] [NumberField H]
  (T : Set (HeightOneSpectrum (𝓞 H)))
  {G : Type*} [CommGroup G] [MulSemiringAction G H] [New.BrumerStark.StablePrimes G T]

/-- The transported action, packaged explicitly as a `ℤ`-linear representation. -/
noncomputable def fractionalIdealRepresentation :
    Representation ℤ G (fractionalIdealsOff (R := 𝓞 H) (K := H) T) where
  toFun g := (fractionalIdealDivAct T g).toIntLinearMap
  map_one' := LinearMap.ext fun I => fractionalIdealDivAct_one T I
  map_mul' g h := LinearMap.ext fun I => fractionalIdealDivAct_mul T g h I

/-- This is the group-algebra module structure induced by the preceding representation;
there is no unrelated or inferred `SMul` instance in the stability theorem below. -/
@[instance_reducible] noncomputable def fractionalIdealGroupModule :
    Module (MonoidAlgebra ℤ G) (fractionalIdealsOff (R := 𝓞 H) (K := H) T) :=
  Module.compHom _ (fractionalIdealRepresentation (H := H) T (G := G)).asAlgebraHom.toRingHom

section GroupModule

attribute [local instance] fractionalIdealGroupModule

lemma of_smul_fractionalIdeal (g : G)
    (I : fractionalIdealsOff (R := 𝓞 H) (K := H) T) :
    MonoidAlgebra.of ℤ G g • I = fractionalIdealDivAct T g I := by
  change ((fractionalIdealRepresentation (H := H) T (G := G)).asAlgebraHom
    (MonoidAlgebra.of ℤ G g)) I = _
  rw [Representation.asAlgebraHom_of]
  rfl

/-- The full group-algebra stability premise required by `principalSubmoduleOfStable`.
The proof is by finite-support induction, using the genuine principal-ideal stability at
each group generator and additive closure of `P` at arbitrary integer coefficients. -/
theorem principalIdealDivisors_group_smul_mem (r : MonoidAlgebra ℤ G)
    {I : fractionalIdealsOff (R := 𝓞 H) (K := H) T}
    (hI : I ∈ principalIdealDivisors H T) :
    r • I ∈ principalIdealDivisors H T := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
      rw [of_smul_fractionalIdeal]
      exact fractionalIdealDivAct_mem_principalIdealDivisors T g hI
  | add r s hr hs =>
      rw [add_smul]
      exact (principalIdealDivisors H T).add_mem hr hs
  | smul z r hr =>
      rw [Algebra.smul_def, mul_smul]
      change (fractionalIdealRepresentation (H := H) T (G := G)).asAlgebraHom
        (algebraMap ℤ (MonoidAlgebra ℤ G) z) (r • I) ∈ principalIdealDivisors H T
      rw [(fractionalIdealRepresentation (H := H) T (G := G)).asAlgebraHom.commutes]
      simpa [Algebra.smul_def] using (principalIdealDivisors H T).zsmul_mem hr z

/-- The exact `P` accepted by the existing `principalSubmoduleOfStable`, now supplied by the
transported source action rather than left as a free hypothesis. -/
noncomputable def principalSubmoduleOfGroupAction :
    Submodule (MonoidAlgebra ℤ G) (fractionalIdealsOff (R := 𝓞 H) (K := H) T) :=
  principalSubmoduleOfStable H T (MonoidAlgebra ℤ G)
    (fun r _ hI => principalIdealDivisors_group_smul_mem T r hI)

@[simp] theorem mem_principalSubmoduleOfGroupAction
    {I : fractionalIdealsOff (R := 𝓞 H) (K := H) T} :
    I ∈ principalSubmoduleOfGroupAction (G := G) T ↔ I ∈ principalIdealDivisors H T := Iff.rfl

end GroupModule
end GroupAlgebra

#print axioms DKSW.IdealDivisorBridge.fractionalIdealDivAct_mem_principalIdealDivisors
#print axioms DKSW.IdealDivisorBridge.principalIdealDivisors_group_smul_mem
#print axioms DKSW.IdealDivisorBridge.principalSubmoduleOfGroupAction
#print axioms DKSW.IdealDivisorBridge.mem_principalSubmoduleOfGroupAction

end DKSW.IdealDivisorBridge
