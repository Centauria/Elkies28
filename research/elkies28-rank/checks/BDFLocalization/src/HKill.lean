import Mathlib.RingTheory.ClassGroup.ExtendedHom
import TauCeti.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.SInteger

open scoped nonZeroDivisors
open IsDedekindDomain

namespace Elkies28.BDF

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
variable (S : Set (HeightOneSpectrum R))

/-- Membership in the `S`-integers is the defining valuation condition. -/
lemma mem_integer_iff {x : K} :
    x ∈ S.integer K ↔ ∀ v ∉ S, v.valuation K x ≤ 1 := Iff.rfl

/-- An element of `v⁻¹` is integral away from `v`. -/
lemma valuation_le_one_of_mem_inv_coeIdeal {v w : HeightOneSpectrum R}
    (hw : w ≠ v) {y : K} (hy : y ∈ (v.asIdeal : FractionalIdeal R⁰ K)⁻¹) :
    w.valuation K y ≤ 1 := by
  obtain ⟨a, ha, haw⟩ : ∃ a ∈ v.asIdeal, a ∉ w.asIdeal := by
    by_contra! hc
    exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)
  have h1 : y * algebraMap R K a ∈ (1 : FractionalIdeal R⁰ K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)).mp hy _
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ ha)
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp h1
  have h2 : w.valuation K (y * algebraMap R K a) ≤ 1 := hr ▸ w.valuation_le_one r
  rwa [map_mul, w.valuation_eq_one_iff_notMem.mpr haw, mul_one] at h2

/-- A prime in `S` extends to the unit ideal in the `S`-integers. -/
@[simp] lemma integer_map_asIdeal_eq_top {v : HeightOneSpectrum R} (hv : v ∈ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal = ⊤ := by
  set A := S.integer K
  set M := Ideal.map (algebraMap R A) v.asIdeal
  have h1 : (1 : K) ∈
      (v.asIdeal : FractionalIdeal R⁰ K) * (v.asIdeal : FractionalIdeal R⁰ K)⁻¹ := by
    rw [FractionalIdeal.coeIdeal_mul_inv _ v.ne_bot]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
  rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul] at h1
  refine Ideal.eq_top_iff_one M |>.mpr ?_
  suffices H : ∀ x ∈ (v.asIdeal : FractionalIdeal R⁰ K) *
      (v.asIdeal : FractionalIdeal R⁰ K)⁻¹, ∃ hx : x ∈ A, (⟨x, hx⟩ : A) ∈ M by
    obtain ⟨hx, hx'⟩ := H 1 (by
      rwa [← FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.mem_coeToSubmodule] at h1)
    have h1A : (⟨1, hx⟩ : A) = 1 := Subtype.val_injective (Subalgebra.coe_one A).symm
    exact h1A ▸ hx'
  intro x hx
  rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul] at hx
  refine Submodule.mul_induction_on hx (fun a ha y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · obtain ⟨a, ha', rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp
      ((FractionalIdeal.mem_coeToSubmodule (I := (v.asIdeal : FractionalIdeal R⁰ K))).mpr ha)
    have hyA : y ∈ A := (mem_integer_iff K S).mpr fun w hw ↦
      have hwv : w ≠ v := by rintro rfl; exact hw hv
      valuation_le_one_of_mem_inv_coeIdeal K hwv
        ((FractionalIdeal.mem_coeToSubmodule (I := (v.asIdeal : FractionalIdeal R⁰ K)⁻¹)).mpr hy)
    have haA : algebraMap R K a ∈ A := A.algebraMap_mem a
    refine ⟨mul_mem haA hyA, ?_⟩
    have he : (⟨algebraMap R K a * y, mul_mem haA hyA⟩ : A) =
        algebraMap R A a * ⟨y, hyA⟩ :=
      Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap])
    rw [he]
    exact Ideal.mul_mem_right _ M (Ideal.mem_map_of_mem _ ha')
  · obtain ⟨hx, hx'⟩ := hx
    obtain ⟨hy, hy'⟩ := hy
    exact ⟨add_mem hx hy, add_mem hx' hy'⟩

end Elkies28.BDF

namespace Elkies28.BDF

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
variable (S : Set (HeightOneSpectrum R))

/-- The requested `hkill`: every prime in `S` dies under extension of ideal classes. -/
theorem extendedHom_classGroupMk_eq_one (v : HeightOneSpectrum R) (hv : v ∈ S) :
    ClassGroup.extendedHom R (S.integer K) v.classGroupMk = 1 := by
  rw [v.classGroupMk_eq_mk0, ClassGroup.extendedHom_mk0']
  have hunit : (Units.map (FractionalIdeal.extendedHom
      (FractionRing (S.integer K)) (S.integer K)).toMonoidHom
      (FractionalIdeal.mk0 (FractionRing R)
        ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)) = 1 := by
    apply Units.ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      Units.val_one, FractionalIdeal.coe_mk0]
    rw [FractionalIdeal.extendedHom_coeIdeal_eq_map,
      integer_map_asIdeal_eq_top K S hv, FractionalIdeal.coeIdeal_top]
  rw [hunit, map_one]

#print axioms Elkies28.BDF.extendedHom_classGroupMk_eq_one
#print axioms Elkies28.BDF.integer_map_asIdeal_eq_top

end Elkies28.BDF
