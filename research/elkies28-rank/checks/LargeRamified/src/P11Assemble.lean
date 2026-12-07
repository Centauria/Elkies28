import P11PairProduct
import P11NumericProbe
import K28ActualCharacterData

set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial hiding eta
open NumberField IsDedekindDomain UniqueFactorizationMonoid
namespace Elkies28.ElevenFibreFinal.ActualCertificate
open Elkies28 Elkies28.ElevenFibreFinal Elkies28.K28KummerWitnessData
open Elkies28.K28ActualCharacterData
open Elkies28.ElevenFibreFinal.TwoResidue
noncomputable section

def twoRows (data : List (ℤ × ℕ)) : List TwoRow :=
  data.map (fun x => twoRow x.1 x.2)

/-- This is the exact Bool gateway to the compiled nonzero-normalized-digit condition.
It does not use a global norm certificate and it never defines a prime. -/
def _root_.Elkies28.ElevenFibreFinal.TwoRow.normalizedDigitBoolean (r : TwoRow) : Bool :=
  normalizedDigitCertified r

lemma _root_.Elkies28.ElevenFibreFinal.TwoRow.normCertificate_of_boolean
    {a : ℤ} {n : ℕ}
    (h : (twoRow a n).normalizedDigitBoolean = true) : normCertificate a n := by
  exact normCertificate_of_normCertified a n (by
    simpa only [TwoRow.normalizedDigitBoolean] using h)

lemma twoRows_self (data : List (ℤ × ℕ)) :
    ∀ x ∈ twoRows data, x = twoRow x.a x.n := by
  intro x hx
  rw [twoRows,List.mem_map] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  cases z
  simp only [twoRow]
  split <;> rfl

lemma twoRows_boolean_certified (data : List (ℤ × ℕ))
    (h : (data.all (fun x => (twoRow x.1 x.2).normalizedDigitBoolean)) = true) :
    ∀ x ∈ twoRows data, normCertificate x.a x.n := by
  intro x hx
  rw [twoRows,List.mem_map] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  cases z with
  | mk a n =>
    have hz' := (List.all_eq_true.mp h) (a,n) hz
    by_cases hd : (11:ℤ) ∣ twoR0 a n ∧ (11:ℤ) ∣ twoR1 a n
    · simpa only [twoRow,if_pos hd] using normCertificate_of_normCertified a n hz'
    · simpa only [twoRow,if_neg hd] using normCertificate_of_normCertified a n hz'

lemma twoRows_prod (data : List (ℤ × ℕ)) :
    TwoRow.rowsProd (twoRows data) = (data.map (fun x => scaledFactor x.1 x.2)).prod := by
  simp only [TwoRow.rowsProd,twoRows,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro x hx
  cases x
  simp only [Function.comp_apply,twoRow]
  split <;> rfl

/-- The common scale occurs to an even length, so it is a global square and can
be cancelled without any unproved local square property of its unit. -/
lemma square_original_of_scaled (v : New.FinPlace K28Cubic.K) (data : List (ℤ × ℕ))
    (hlen : data.length%2=0)
    (hs : IsSquare (algebraMap K28Cubic.K (New.LocField v)
      ((data.map (fun x => scaledFactor x.1 x.2)).prod))) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct data))) := by
  simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap] at hs ⊢
  rw [scaledIntegralProduct_eq] at hs
  simp only [map_mul,map_pow] at hs
  let d := algebraMap K28Cubic.K (New.LocField v)
    (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (algebraMap ℤ (𝓞 K28Cubic.K) EtaD))
  have hd0 : d ≠ 0 := by dsimp [d]; norm_num [EtaD]
  have hk : data.length = 2*(data.length/2) := by omega
  have hp : IsSquare (d^data.length) := by
    rw [hk,pow_mul]
    exact ⟨d^(data.length/2),by ring⟩
  apply IsSquare.of_mul_right (y := d^data.length) (pow_ne_zero _ hd0) ?_ hp
  simpa only [d,mul_comm] using hs

lemma square_original_one (data : List (ℤ × ℕ)) (r s : ℤ)
    (hlen : data.length%2=0)
    (hr : oneResidueProduct (oneRowsProd data)=r*r%11)
    (hrs : r*s%11=1) :
    IsSquare (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct data))) :=
  square_original_of_scaled vOne data hlen (one_scaled_square data r s hr hrs)

lemma square_original_two (data : List (ℤ × ℕ)) (half : ℕ) (r s : ℤ × ℤ)
    (hlen : data.length%2=0)
    (hbool : (data.all (fun x => (twoRow x.1 x.2).normalizedDigitBoolean)) = true)
    (hsum : ((twoRows data).map (fun x => x.e)).sum=2*half)
    (hr : pairProduct (twoRows data)=modPair (pairMul r r))
    (hrs : modPair (pairMul r s)=(1,0)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct data))) := by
  apply square_original_of_scaled vTwo data hlen
  rw [← twoRows_prod]
  exact two_scaled_square (twoRows data) half r s (twoRows_self data)
    (twoRows_boolean_certified data hbool) hsum hr hrs

lemma square_chunks (v : New.FinPlace K28Cubic.K) (chunks : List (List (ℤ × ℕ)))
    (h : ∀ c ∈ chunks, IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct c)))) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chunks.flatten))) := by
  induction chunks with
  | nil => simp [integralProduct]
  | cons c rest ih =>
    rw [List.flatten_cons,integralProduct,List.map_append,List.prod_append,map_mul,map_mul]
    exact (h c (by simp)).mul (ih (fun c hc => h c (by simp [hc])))

lemma square_groups (v : New.FinPlace K28Cubic.K) (groups : List (List (List (ℤ × ℕ))))
    (h : ∀ g ∈ groups, IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct g.flatten)))) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct groups.flatten.flatten))) := by
  induction groups with
  | nil => simp [integralProduct]
  | cons g rest ih =>
    rw [List.flatten_cons,List.flatten_append,integralProduct,List.map_append,
      List.prod_append,map_mul,map_mul]
    apply (h g (by simp)).mul
    exact ih (fun g hg => h g (by simp [hg]))

end
end Elkies28.ElevenFibreFinal.ActualCertificate
