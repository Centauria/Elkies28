import K28SmallPlaceOdd
import K28HenselBridge
import K28KummerWitnessData

/-!
Finite, kernel-checked interfaces for the small-place local-square goal.
No concrete enumeration or local-square bit is asserted here.
-/

open scoped NumberField
open NumberField IsDedekindDomain

namespace Elkies28.K28ActualKummerCharacter

noncomputable section

open Elkies28.K28HenselBridge
open Elkies28.K28KummerWitnessData

/-- Exactly the `hsq` obligation of `ordinaryCharacter`. -/
def SmallPlaceLocalSquareCertificate (u : K28Cubic.Kˣ) : Prop :=
  ∀ v ∈ smallKPlaces,
    IsSquare (algebraMap K28Cubic.K (New.LocField v) u.val)

/-- A finite list becomes a proof as soon as it is proved to enumerate the
actual small places and every listed entry carries a local-square proof. -/
theorem smallPlaceLocalSquareCertificate_of_list
    (u : K28Cubic.Kˣ) (places : List (HeightOneSpectrum (𝓞 K28Cubic.K)))
    (henum : smallKPlaces = {v | v ∈ places})
    (hsq : ∀ v ∈ places,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) u.val)) :
    SmallPlaceLocalSquareCertificate u := by
  intro v hv
  rw [henum] at hv
  exact hsq v hv

/-- Squares in a fixed local field are closed under a finite list product. -/
theorem isSquare_algebraMap_list_prod
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (xs : List (𝓞 K28Cubic.K))
    (hx : ∀ x ∈ xs,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) (algebraMap (𝓞 K28Cubic.K) K28Cubic.K x))) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K xs.prod)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.prod_cons, map_mul]
      exact (hx x (by simp)).mul (ih (fun y hy => hx y (by simp [hy])))

/-- Odd Hensel certificates for all integral factors assemble into a local
square proof for their product.  This lemma does not claim that the recovered
witness factors satisfy these congruences. -/
theorem isSquare_integralProduct_of_odd_mem_sub_one
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (h2 : (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (data : List (ℤ × ℕ))
    (hx : ∀ p ∈ data, integralFactor p.1 p.2 - 1 ∈ v.asIdeal) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct data))) := by
  apply isSquare_algebraMap_list_prod
  intro x hxmem
  simp only [integralProduct, List.mem_map] at hxmem
  obtain ⟨p, hp, rfl⟩ := hxmem
  apply isSquare_algebraMap_of_mem_pow_of_odd v h2 _ 1 (by omega)
  simpa only [pow_one] using hx p hp

#print sig smallPlaceLocalSquareCertificate_of_list
#print sig isSquare_algebraMap_list_prod
#print sig isSquare_integralProduct_of_odd_mem_sub_one
#print axioms smallPlaceLocalSquareCertificate_of_list
#print axioms isSquare_algebraMap_list_prod
#print axioms isSquare_integralProduct_of_odd_mem_sub_one

end
end Elkies28.K28ActualKummerCharacter
