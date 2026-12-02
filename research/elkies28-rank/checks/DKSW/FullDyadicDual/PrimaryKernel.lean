import New.LiteratureInputs.BrumerStarkDual
import DyadicIntegralKernel

/-!
# Primary projection and unbounded Pontryagin characters

A character in the kernel of the primary projection is killed by the complementary
modulus. Over the dyadic integers this gives a genuine statement for arbitrary
`Q/Z`-characters, not only for bounded characters.
-/

noncomputable section

open scoped TensorProduct

namespace DKSW.FullDyadicDual

open New New.OddPart ERH.LiteratureInputs

variable {A : Type*} [AddCommGroup A]

/-- Postcomposition preserves anti-invariant characters. -/
def postcompose {C D : Type*} [AddCommGroup C] [AddCommGroup D]
    (c : A →+ A) (f : C →+ D) :
    antiInvariantDual C c →+ antiInvariantDual D c where
  toFun x := ⟨f.comp x.val, by
    ext a
    change f (x.val (c a)) = -f (x.val a)
    have hx := DFunLike.congr_fun x.property a
    change x.val (c a) = -x.val a at hx
    rw [hx, map_neg]⟩
  map_zero' := by ext a; exact map_zero f
  map_add' x y := by ext a; exact map_add f (x.val a) (y.val a)

/-- Projection of an unbounded character to its finite primary component. -/
noncomputable def primaryCharacter {k t : ℕ} [NeZero (k * t)] (ht : k.Coprime t)
    (c : A →+ A) (hexp : ∀ a : A, (k * t) • a = 0) :
    antiInvariantDual QZ c →+ antiInvariantDual (ZMod k) c :=
  (postcompose c (SelmerLayer.projectPrimary ht)).comp
    (finiteDualEquivQZ (k * t) c hexp).symm.toAddMonoidHom

/-- The kernel of the primary projection is killed by the complementary factor. -/
theorem nsmul_eq_zero_of_primaryCharacter_eq_zero
    {k t : ℕ} [NeZero (k * t)] (ht : k.Coprime t) (c : A →+ A)
    (hexp : ∀ a : A, (k * t) • a = 0) (f : antiInvariantDual QZ c)
    (hf : primaryCharacter ht c hexp f = 0) : t • f = 0 := by
  let g : antiInvariantDual (ZMod (k * t)) c :=
    (finiteDualEquivQZ (k * t) c hexp).symm f
  have hg (a : A) : SelmerLayer.projectPrimary ht (g.val a) = 0 := by
    have ha := congrArg (fun u : antiInvariantDual (ZMod k) c ↦ u.val a) hf
    change SelmerLayer.projectPrimary ht (g.val a) = 0 at ha
    exact ha
  have hgt : t • g = 0 := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro a
    change t • g.val a = 0
    apply (ZMod.chineseRemainder ht).injective
    rw [map_nsmul, map_zero]
    apply Prod.ext
    · change t • ((ZMod.chineseRemainder ht) (g.val a)).1 = 0
      have hga := hg a
      change ((ZMod.chineseRemainder ht) (g.val a)).1 = 0 at hga
      rw [hga, nsmul_zero]
    · change t • ((ZMod.chineseRemainder ht) (g.val a)).2 = 0
      simp [ZMod.natCast_self]
  have hrepresent : finiteDualToQZ (k * t) c g = f :=
    (finiteDualEquivQZ (k * t) c hexp).apply_symm_apply f
  calc
    t • f = t • finiteDualToQZ (k * t) c g := congrArg (t • ·) hrepresent.symm
    _ = finiteDualToQZ (k * t) c (t • g) := (map_nsmul _ _ _).symm
    _ = 0 := by rw [hgt, map_zero]

/-- Finite primary projection commutes with precomposition. -/
theorem primaryCharacter_precomp_apply
    {k t : ℕ} [NeZero (k * t)] (ht : k.Coprime t) (c : A →+ A)
    (hexp : ∀ a : A, (k * t) • a = 0) (a : A →+ A)
    (f f' : antiInvariantDual QZ c) (h : f'.val = f.val.comp a) (x : A) :
    (primaryCharacter ht c hexp f').val x = (primaryCharacter ht c hexp f).val (a x) := by
  have hf : ((finiteDualEquivQZ (k * t) c hexp).symm f').val =
      ((finiteDualEquivQZ (k * t) c hexp).symm f).val.comp a := by
    apply AddMonoidHom.ext
    intro y
    apply QZ.ofZMod_injective
    change (finiteDualEquivQZ (k * t) c hexp
      ((finiteDualEquivQZ (k * t) c hexp).symm f')).val y =
        (finiteDualEquivQZ (k * t) c hexp
          ((finiteDualEquivQZ (k * t) c hexp).symm f)).val (a y)
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact DFunLike.congr_fun h y
  change SelmerLayer.projectPrimary ht
      (((finiteDualEquivQZ (k * t) c hexp).symm f').val x) =
    SelmerLayer.projectPrimary ht
      (((finiteDualEquivQZ (k * t) c hexp).symm f).val (a x))
  exact congrArg (SelmerLayer.projectPrimary ht) (DFunLike.congr_fun hf x)

/-- A complementary factor coprime to a positive power of two is odd. -/
theorem not_two_dvd_of_coprime_two_pow {B t : ℕ} (hB : 0 < B)
    (ht : (2 ^ B).Coprime t) : ¬ 2 ∣ t := by
  intro htwo
  have hpow : 2 ∣ 2 ^ B := dvd_pow_self 2 (Nat.ne_of_gt hB)
  have hone : 2 ∣ 1 := by
    have h := Nat.dvd_gcd hpow htwo
    rwa [ht] at h
  omega

/-- Dyadic tensor vanishing for an arbitrary full anti-invariant character whose
finite primary projection vanishes. -/
theorem one_tmul_eq_zero_of_primaryCharacter_eq_zero_two
    {B t : ℕ} [NeZero (2 ^ B * t)] (hB : 0 < B) (ht : (2 ^ B).Coprime t)
    (c : A →+ A) (hexp : ∀ a : A, (2 ^ B * t) • a = 0)
    (f : antiInvariantDual QZ c) (hf : primaryCharacter ht c hexp f = 0) :
    (1 : ℤ_[2]) ⊗ₜ[ℤ] f = 0 := by
  have htors := nsmul_eq_zero_of_primaryCharacter_eq_zero ht c hexp f hf
  have hodd : ¬ (2 : ℤ) ∣ (t : ℤ) := by
    exact_mod_cast not_two_dvd_of_coprime_two_pow hB ht
  exact DKSW.SourceAnnihilation.one_tmul_eq_zero_of_not_two_dvd_zsmul_eq_zero
    hodd (by exact_mod_cast htors)

#print axioms primaryCharacter_precomp_apply
#print axioms nsmul_eq_zero_of_primaryCharacter_eq_zero
#print axioms not_two_dvd_of_coprime_two_pow
#print axioms one_tmul_eq_zero_of_primaryCharacter_eq_zero_two

end DKSW.FullDyadicDual
