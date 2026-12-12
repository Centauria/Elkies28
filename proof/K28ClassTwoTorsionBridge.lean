import K28OrdinarySemanticCompat
import K28AnalyticClassNumber
import ClassCountIndexReduction
import K28Audit.AxiomCheck

open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors BigOperators

/-!
# Square ideal two-torsion and an ordinary-class connector.

The generic results are proofs about actual fractional ideals and their class
maps. They do not supply ideal valuations, non-squareness, or class generation.
The K28-specific final theorem keeps the required square identities, class
identification and non-square data as explicit assumptions.
-/

namespace Elkies28.K28ClassTwoTorsionBridge

noncomputable section

variable {R : Type*} [CommRing R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K] [IsDedekindDomain R]

noncomputable def fieldUnitOfAlgebraUnit : Rˣ →* Kˣ :=
  Units.map (algebraMap R K).toMonoidHom

@[simp] theorem coe_fieldUnitOfAlgebraUnit (u : Rˣ) :
    (fieldUnitOfAlgebraUnit (R := R) (K := K) u : K) = algebraMap R K (u : R) := rfl

def unitTimesFieldSquare (x : Kˣ) : Prop :=
  ∃ u : Rˣ, ∃ y : Kˣ, x = fieldUnitOfAlgebraUnit u * y ^ 2

 theorem toPrincipalIdeal_fieldUnitOfAlgebraUnit (u : Rˣ) :
    toPrincipalIdeal R K (fieldUnitOfAlgebraUnit u) = 1 := by
  rw [toPrincipalIdeal_eq_iff]
  have hu0 : (fieldUnitOfAlgebraUnit (R := R) (K := K) u : K) ≠ 0 :=
    Units.ne_zero (fieldUnitOfAlgebraUnit (R := R) (K := K) u)
  exact (FractionalIdeal.spanSingleton_eq_one_iff hu0).mpr ⟨u, rfl⟩

 theorem principal_iff_unitTimesFieldSquare_of_spanSingleton_eq_sq
    (J : (FractionalIdeal R⁰ K)ˣ) (x : Kˣ)
    (h : FractionalIdeal.spanSingleton R⁰ (x : K) = (J : FractionalIdeal R⁰ K) ^ 2) :
    J ∈ (toPrincipalIdeal R K).range ↔ unitTimesFieldSquare (R := R) x := by
  have hxJ : toPrincipalIdeal R K x = J ^ 2 := toPrincipalIdeal_eq_iff.mpr h
  constructor
  · rintro ⟨y, hy⟩
    have hxy : FractionalIdeal.spanSingleton R⁰ (x : K) =
        FractionalIdeal.spanSingleton R⁰ ((y : K) ^ 2) := by
      rw [h, ← hy]
      simp [pow_two]
    obtain ⟨z, hz⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hxy
    refine ⟨z⁻¹, y, ?_⟩
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, coe_fieldUnitOfAlgebraUnit]
    rw [← hz]
    simp [Units.smul_def, Algebra.smul_def, mul_comm]
  · rintro ⟨u, y, rfl⟩
    have hsquares : J ^ 2 = toPrincipalIdeal R K y ^ 2 := by
      rw [← hxJ, map_mul, map_pow, toPrincipalIdeal_fieldUnitOfAlgebraUnit, one_mul]
    have hJy : J = toPrincipalIdeal R K y :=
      FractionalIdeal.pow_left_injective (R := R) (K := K) (n := 2) (by norm_num) hsquares
    exact ⟨y, hJy.symm⟩

 theorem class_eq_one_iff_unitTimesFieldSquare_of_spanSingleton_eq_sq
    (J : (FractionalIdeal R⁰ K)ˣ) (x : Kˣ)
    (h : FractionalIdeal.spanSingleton R⁰ (x : K) = (J : FractionalIdeal R⁰ K) ^ 2) :
    ClassGroup.mk K J = 1 ↔ unitTimesFieldSquare (R := R) x := by
  rw [ClassGroup.mk_eq_one_iff_exists]
  exact principal_iff_unitTimesFieldSquare_of_spanSingleton_eq_sq J x h

 theorem toPrincipalIdeal_eq_sq_of_spanSingleton
    {J : (FractionalIdeal R⁰ K)ˣ} {x : Kˣ}
    (h : FractionalIdeal.spanSingleton R⁰ (x : K) = (J : FractionalIdeal R⁰ K) ^ 2) :
    toPrincipalIdeal R K x = J ^ 2 := toPrincipalIdeal_eq_iff.mpr h

 theorem unitTimesFieldSquare_one : unitTimesFieldSquare (R := R) (1 : Kˣ) := by
  exact ⟨1, 1, by simp [unitTimesFieldSquare, fieldUnitOfAlgebraUnit]⟩

 theorem unitTimesFieldSquare_mul {x z : Kˣ}
    (hx : unitTimesFieldSquare (R := R) x) (hz : unitTimesFieldSquare (R := R) z) :
    unitTimesFieldSquare (R := R) (x * z) := by
  obtain ⟨u, y, hy⟩ := hx
  obtain ⟨v, w, hw⟩ := hz
  refine ⟨u * v, y * w, ?_⟩
  rw [map_mul, hy, hw, mul_pow]
  ac_rfl

 theorem unitTimesFieldSquare_mul_fieldUnitOfAlgebraUnit_iff (x : Kˣ) (u : Rˣ) :
    unitTimesFieldSquare (R := R) (x * fieldUnitOfAlgebraUnit u) ↔
      unitTimesFieldSquare (R := R) x := by
  constructor
  · rintro ⟨v, y, hy⟩
    refine ⟨v * u⁻¹, y, ?_⟩
    rw [map_mul, map_inv]
    calc
      x = (x * fieldUnitOfAlgebraUnit u) * (fieldUnitOfAlgebraUnit u)⁻¹ := by group
      _ = _ := by rw [hy]; ac_rfl
  · rintro ⟨v, y, hy⟩
    refine ⟨v * u, y, ?_⟩
    rw [map_mul, hy]
    ac_rfl

/-- The product of signed powers of a finite family of nonzero field elements. -/
noncomputable def familyElement {ι : Type*} [Fintype ι]
    (x : ι → Kˣ) (e : ι → ℤ) : Kˣ := ∏ i, x i ^ e i

/-- The corresponding product of signed powers of invertible fractional ideals. -/
noncomputable def familyIdeal {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (e : ι → ℤ) :
    (FractionalIdeal R⁰ K)ˣ := ∏ i, J i ^ e i

 theorem familyElement_add {ι : Type*} [Fintype ι] (x : ι → Kˣ) (e f : ι → ℤ) :
    familyElement x (e + f) = familyElement x e * familyElement x f := by
  classical
  simp [familyElement, zpow_add, Finset.prod_mul_distrib]

 theorem familyIdeal_add {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (e f : ι → ℤ) :
    familyIdeal J (e + f) = familyIdeal J e * familyIdeal J f := by
  classical
  simp [familyIdeal, zpow_add, Finset.prod_mul_distrib]

 theorem toPrincipalIdeal_familyElement {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2) (e : ι → ℤ) :
    toPrincipalIdeal R K (familyElement x e) = familyIdeal J e ^ 2 := by
  classical
  calc
    toPrincipalIdeal R K (familyElement x e) =
        ∏ i, (toPrincipalIdeal R K (x i)) ^ e i := by
          simp [familyElement]
    _ = ∏ i, (J i ^ 2) ^ e i := by
          apply Finset.prod_congr rfl
          intro i _
          rw [toPrincipalIdeal_eq_sq_of_spanSingleton (h i)]
    _ = ∏ i, (J i ^ e i) ^ 2 := by
          apply Finset.prod_congr rfl
          intro i _
          group
    _ = familyIdeal J e ^ 2 := by
          simpa [familyIdeal] using
            (Finset.prod_pow Finset.univ 2 (fun i => J i ^ e i))

 theorem family_principal_iff {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2) (e : ι → ℤ) :
    familyIdeal J e ∈ (toPrincipalIdeal R K).range ↔
      unitTimesFieldSquare (R := R) (familyElement x e) := by
  apply principal_iff_unitTimesFieldSquare_of_spanSingleton_eq_sq
  exact toPrincipalIdeal_eq_iff.mp (toPrincipalIdeal_familyElement J x h e)

 theorem family_class_eq_one_iff {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2) (e : ι → ℤ) :
    ClassGroup.mk K (familyIdeal J e) = 1 ↔
      unitTimesFieldSquare (R := R) (familyElement x e) := by
  apply class_eq_one_iff_unitTimesFieldSquare_of_spanSingleton_eq_sq
  exact toPrincipalIdeal_eq_iff.mp (toPrincipalIdeal_familyElement J x h e)

 theorem family_class_ne_one {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2) (e : ι → ℤ)
    (hn : ¬ unitTimesFieldSquare (R := R) (familyElement x e)) :
    ClassGroup.mk K (familyIdeal J e) ≠ 1 := by
  exact mt (family_class_eq_one_iff J x h e).mp hn

 theorem ofMul_class_familyIdeal {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (e : ι → ℤ) :
    Additive.ofMul (ClassGroup.mk K (familyIdeal J e)) =
      ∑ i, e i • Additive.ofMul (ClassGroup.mk K (J i)) := by
  classical
  simp [familyIdeal]

/-- Zero/one integral exponents for a binary coefficient vector. -/
def binaryExponent {ι : Type*} (c : ι → ZMod 2) (i : ι) : ℤ :=
  if c i = 0 then 0 else 1

noncomputable def binaryElement {ι : Type*} [Fintype ι]
    (x : ι → Kˣ) (c : ι → ZMod 2) : Kˣ := familyElement x (binaryExponent c)

noncomputable def binaryIdeal {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (c : ι → ZMod 2) :
    (FractionalIdeal R⁰ K)ˣ := familyIdeal J (binaryExponent c)

 theorem binary_class_eq_one_iff {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2) (c : ι → ZMod 2) :
    ClassGroup.mk K (binaryIdeal J c) = 1 ↔
      unitTimesFieldSquare (R := R) (binaryElement x c) := by
  exact family_class_eq_one_iff J x h (binaryExponent c)

 theorem binary_class_ne_one {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2) (c : ι → ZMod 2)
    (hn : ¬ unitTimesFieldSquare (R := R) (binaryElement x c)) :
    ClassGroup.mk K (binaryIdeal J c) ≠ 1 := by
  exact mt (binary_class_eq_one_iff J x h c).mp hn

noncomputable def binaryClassGenerator {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2) (i : ι) :
    ClassCount.twoTorsion (Additive (ClassGroup R)) := by
  refine ⟨Additive.ofMul (ClassGroup.mk K (J i)), AddSubgroup.torsionBy.nsmul_iff.mpr ?_⟩
  have hsq : ClassGroup.mk K (J i) ^ 2 = 1 := by
    rw [← map_pow, ← toPrincipalIdeal_eq_sq_of_spanSingleton (h i),
      ClassGroup.mk_toPrincipalIdeal]
  change Additive.ofMul (ClassGroup.mk K (J i) ^ 2) = Additive.ofMul 1
  rw [hsq]

noncomputable def binaryClassHom {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2) :
    (ι → ZMod 2) →ₗ[ZMod 2] ClassCount.twoTorsion (Additive (ClassGroup R)) :=
  Fintype.linearCombination (ZMod 2) (binaryClassGenerator J x h)

 theorem coe_binaryClassHom_apply {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2) (c : ι → ZMod 2) :
    (binaryClassHom J x h c : Additive (ClassGroup R)) =
      Additive.ofMul (ClassGroup.mk K (binaryIdeal J c)) := by
  classical
  simp only [binaryClassHom, Fintype.linearCombination_apply,
    AddSubmonoidClass.coe_finsetSum, binaryClassGenerator, SetLike.val_smul]
  change ∑ i, (c i).val • Additive.ofMul (ClassGroup.mk K (J i)) =
    Additive.ofMul (ClassGroup.mk K (binaryIdeal J c))
  rw [binaryIdeal, ofMul_class_familyIdeal]
  apply Finset.sum_congr rfl
  intro i _
  have zmod2_eq (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert
  rcases zmod2_eq (c i) with hi | hi <;>
    simp [hi, binaryExponent, ZMod.val_one]

 theorem binaryClassHom_eq_zero_iff {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2) (c : ι → ZMod 2) :
    binaryClassHom J x h c = 0 ↔ unitTimesFieldSquare (R := R) (binaryElement x c) := by
  rw [← binary_class_eq_one_iff J x h c]
  change binaryClassHom J x h c = 0 ↔
    Additive.ofMul (ClassGroup.mk K (binaryIdeal J c)) = (0 : Additive (ClassGroup R))
  rw [← coe_binaryClassHom_apply J x h c]
  exact Subtype.ext_iff

 theorem injective_binaryClassHom_iff {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2) :
    Function.Injective (binaryClassHom J x h) ↔
      ∀ c, unitTimesFieldSquare (R := R) (binaryElement x c) → c = 0 := by
  rw [injective_iff_map_eq_zero (binaryClassHom J x h)]
  apply forall_congr'
  intro c
  rw [binaryClassHom_eq_zero_iff]

/-- A finite signed product of supplied algebraic-unit square-class representatives. -/
noncomputable def unitRepresentativeProduct {ι : Type*} [Fintype ι]
    (u : ι → Rˣ) (e : ι → ℤ) : Rˣ := ∏ i, u i ^ e i

 theorem unitTimesFieldSquare_mul_unitRepresentativeProduct_iff {ι : Type*} [Fintype ι]
    (x : Kˣ) (u : ι → Rˣ) (e : ι → ℤ) :
    unitTimesFieldSquare (R := R)
      (x * fieldUnitOfAlgebraUnit (unitRepresentativeProduct u e)) ↔
    unitTimesFieldSquare (R := R) x := by
  exact unitTimesFieldSquare_mul_fieldUnitOfAlgebraUnit_iff x _

section Ordinary

open Elkies28.K28OrdinaryPresentation
open Elkies28.K28OrdinarySemanticCompat
open Elkies28.K28IntegralKernelObstruction

/-- Lift signed coefficients on twenty selected columns to all retained ordinary
coordinates. Repeated selected columns are handled by addition; no injectivity
of the selector is assumed. -/
noncomputable def ordinarySelectorLift (selector : Fin 20 → Fin 92638)
    (e : Fin 20 → ℤ) (j : Fin 92638) : ℤ :=
  ∑ t, if selector t = j then e t else 0

 theorem ordinaryPi_ordinarySelectorLift (selector : Fin 20 → Fin 92638)
    (e : Fin 20 → ℤ) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (ordinarySelectorLift selector e) =
      ∑ t, e t • ordinaryClass (selector t) := by
  classical
  rw [Elkies28.K28OrdinaryPresentation.ordinaryPi_apply]
  calc
    (∑ j, ordinarySelectorLift selector e j • ordinaryClass j) =
        ∑ j, ∑ t, (if selector t = j then e t else 0) • ordinaryClass j := by
          simp [ordinarySelectorLift, Finset.sum_smul]
    _ = ∑ t, ∑ j, (if selector t = j then e t else 0) • ordinaryClass j :=
      Finset.sum_comm
    _ = ∑ t, e t • ordinaryClass (selector t) := by
      apply Finset.sum_congr rfl
      intro t _
      simp [ite_smul]

 theorem ordinaryPi_binaryExponent_eq_coe_binaryClassHom
    (selector : Fin 20 → Fin 92638)
    (J : Fin 20 → (FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K)ˣ)
    (x : Fin 20 → K28Cubic.Kˣ)
    (h : ∀ t, FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (x t : K28Cubic.K) =
      (J t : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) ^ 2)
    (hclass : ∀ t, ClassGroup.mk K28Cubic.K (J t) =
      (ordinaryPrime (selector t)).classGroupMk)
    (c : Fin 20 → ZMod 2) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (ordinarySelectorLift selector (binaryExponent c)) =
    (binaryClassHom J x h c : Additive (ClassGroup (𝓞 K28Cubic.K))) := by
  rw [coe_binaryClassHom_apply, ordinaryPi_ordinarySelectorLift, binaryIdeal,
    ofMul_class_familyIdeal]
  apply Finset.sum_congr rfl
  intro t _
  rw [hclass t]
  rfl

/-- The exact ordinary-class fiber test for the selected binary family. -/
 theorem ordinaryPi_binaryExponent_eq_zero_iff
    (selector : Fin 20 → Fin 92638)
    (J : Fin 20 → (FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K)ˣ)
    (x : Fin 20 → K28Cubic.Kˣ)
    (h : ∀ t, FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (x t : K28Cubic.K) =
      (J t : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) ^ 2)
    (hclass : ∀ t, ClassGroup.mk K28Cubic.K (J t) =
      (ordinaryPrime (selector t)).classGroupMk)
    (c : Fin 20 → ZMod 2) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (ordinarySelectorLift selector (binaryExponent c)) = 0 ↔
    unitTimesFieldSquare (R := 𝓞 K28Cubic.K) (binaryElement x c) := by
  rw [ordinaryPi_binaryExponent_eq_coe_binaryClassHom selector J x h hclass c]
  constructor
  · intro hc
    apply (binaryClassHom_eq_zero_iff J x h c).mp
    apply Subtype.ext
    exact hc
  · intro hs
    have hz := (binaryClassHom_eq_zero_iff J x h c).mpr hs
    exact congrArg Subtype.val hz

/-- A non-square-class product gives a nonprincipal selected ordinary class. -/
 theorem ordinaryPi_binaryExponent_ne_zero
    (selector : Fin 20 → Fin 92638)
    (J : Fin 20 → (FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K)ˣ)
    (x : Fin 20 → K28Cubic.Kˣ)
    (h : ∀ t, FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (x t : K28Cubic.K) =
      (J t : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) ^ 2)
    (hclass : ∀ t, ClassGroup.mk K28Cubic.K (J t) =
      (ordinaryPrime (selector t)).classGroupMk)
    (c : Fin 20 → ZMod 2)
    (hn : ¬ unitTimesFieldSquare (R := 𝓞 K28Cubic.K) (binaryElement x c)) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (ordinarySelectorLift selector (binaryExponent c)) ≠ 0 := by
  exact mt (ordinaryPi_binaryExponent_eq_zero_iff selector J x h hclass c).mp hn

/-- Twenty independent genuine square ideal classes force the ordinary
class two-rank to be at least twenty. The hypotheses are arithmetic inputs;
no ordinary generation or matrix nullity statement supplies them here. -/
theorem twenty_le_ordinary_twoRank_of_injective
    (selector : Fin 20 → Fin 92638)
    (J : Fin 20 → (FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K)ˣ)
    (x : Fin 20 → K28Cubic.Kˣ)
    (h : ∀ t, FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (x t : K28Cubic.K) =
      (J t : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) ^ 2)
    (hinj : Function.Injective (binaryClassHom J x h)) :
    20 ≤ ClassCount.twoRank OrdinaryClassGroup28 := by
  have hle := (binaryClassHom J x h).finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
  exact hle

/-- A square-class independent family of twenty ideal classes gives an exact
lower divisor of the actual ordinary class number, not an upper bound or an
identification with the presented relation quotient. -/
theorem two_pow_twenty_dvd_classNumber_of_injective
    (selector : Fin 20 → Fin 92638)
    (J : Fin 20 → (FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K)ˣ)
    (x : Fin 20 → K28Cubic.Kˣ)
    (h : ∀ t, FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (x t : K28Cubic.K) =
      (J t : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) ^ 2)
    (hinj : Function.Injective (binaryClassHom J x h)) :
    2 ^ 20 ∣ NumberField.classNumber K28Cubic.K := by
  have hdiv := (Nat.pow_dvd_pow 2
    (twenty_le_ordinary_twoRank_of_injective selector J x h hinj)).trans
    (ClassCount.two_pow_twoRank_dvd_card (C := OrdinaryClassGroup28))
  rw [K28AnalyticClassNumber.natCard_ordinaryClassGroup] at hdiv
  exact hdiv

end Ordinary

end
end Elkies28.K28ClassTwoTorsionBridge
