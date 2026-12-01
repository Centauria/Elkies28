import AwayTwoGroupRing
import New.Congruences.FirstOrder.RitterWeissMinusCoefficients

/-! # From the away-from-two Fitting input to integral minus-class annihilation

This is the Strong Brumer–Stark step in the proof of DKSW Theorem 2.4.
No odd-only `StrongBrumerStarkStatement` predicate is used.
-/
noncomputable section

open scoped TensorProduct MonoidAlgebra

namespace DKSW.AwayTwo

open New.OddPart New.OddPart.RitterWeiss.Tate New.BrumerStark

local notation "K" => Localization.Away (2 : ℤ)

variable {D N : Type} [CommGroup D] [AddCommGroup N] [Module ℤ[D] N]

private local instance (c : D) : Algebra ℤ[D] (minusGroupRing K D c) :=
  minusScalarAlgebra K c

/-- The genuine full-dual Strong Brumer–Stark Fitting input implies the exact
away-from-two tensor relation on the original integral minus quotient. -/
theorem one_tmul_eq_zero_of_mem_fitt
    [Finite N] (c : D) (hc : c * c = 1) (θ : ℤ[D])
    [Module.Finite (minusGroupRing K D c)
      ((minusGroupRing K D c) ⊗[ℤ[D]] (contragredient (D := D) (N := N)).asModule)]
    (hfit : algebraMap ℤ[D] (minusGroupRing K D c) (groupRingInvolution ℤ D θ) ∈
      New.Selmer.fitt (minusGroupRing K D c)
        ((minusGroupRing K D c) ⊗[ℤ[D]] (contragredient (D := D) (N := N)).asModule))
    (n : N) :
    (1 : K) ⊗ₜ[ℤ] (Submodule.Quotient.mk (θ • n) : N ⧸ normImage c N) = 0 := by
  apply one_tmul_eq_zero_of_contragredient c hc θ
  intro f
  exact minus_tmul_eq_zero_of_mem_fitt K c (contragredient (D := D) (N := N)).asModule
    (groupRingInvolution ℤ D θ) hfit f


/-- The same Fitting input in the two-power form consumed by the full-ray
principal-correction construction. -/
theorem exists_two_pow_zsmul_eq_zero_of_mem_fitt
    [Finite N] (c : D) (hc : c * c = 1) (θ : ℤ[D])
    [Module.Finite (minusGroupRing K D c)
      ((minusGroupRing K D c) ⊗[ℤ[D]] (contragredient (D := D) (N := N)).asModule)]
    (hfit : algebraMap ℤ[D] (minusGroupRing K D c) (groupRingInvolution ℤ D θ) ∈
      New.Selmer.fitt (minusGroupRing K D c)
        ((minusGroupRing K D c) ⊗[ℤ[D]] (contragredient (D := D) (N := N)).asModule))
    (n : N) :
    ∃ m : ℕ, ((2 : ℤ) ^ m) •
      (Submodule.Quotient.mk (θ • n) : N ⧸ normImage c N) = 0 := by
  exact DKSW.SourceAnnihilation.exists_two_pow_zsmul_eq_zero_of_one_tmul_eq_zero
    (one_tmul_eq_zero_of_mem_fitt c hc θ hfit n)

#print axioms one_tmul_eq_zero_of_mem_fitt
#print axioms exists_two_pow_zsmul_eq_zero_of_mem_fitt
#print axioms New.OddPart.RitterWeiss.Tate.minus_tmul_eq_zero_of_mem_fitt

end DKSW.AwayTwo
