import P11Rows

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open Polynomial hiding eta
open NumberField IsDedekindDomain UniqueFactorizationMonoid
namespace Elkies28.ElevenFibreFinal
open Elkies28.K28EtaGenerator Elkies28.K28SmallResidueTwo Elkies28.K28KummerWitnessData
noncomputable section

local instance primeEleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

namespace TwoResidue

/-- Computations are in the genuine quadratic residue algebra O/vTwo; the
last pair is a representative in O, not a new prime or a scalar root in K. -/
def pair (p : ℤ × ℤ) : 𝓞 K28Cubic.K :=
  algebraMap ℤ _ p.1 + algebraMap ℤ _ p.2 * eta

def modPair (p : ℤ × ℤ) : ℤ × ℤ := (p.1 % 11,p.2 % 11)

def pairMul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1*q.1-2*p.2*q.2,p.1*q.2+p.2*q.1-9*p.2*q.2)

def digitPair (x : TwoRow) : ℤ × ℤ := modPair (x.d0,x.d1)

def pairProduct : List TwoRow → ℤ × ℤ
  | [] => (1,0)
  | x::xs => modPair (pairMul (digitPair x) (pairProduct xs))

lemma int_sub_mod_mem (z : ℤ) :
    algebraMap ℤ (𝓞 K28Cubic.K) z - algebraMap ℤ _ (z%11) ∈ vTwo.asIdeal := by
  have hd : (11:ℤ) ∣ z-z%11 := by
    rw [Int.emod_def z 11]
    exact ⟨z/11, by ring⟩
  simpa only [map_sub,map_mul,map_ofNat] using intTwo_mem (z-z%11) hd

lemma pair_sub_modPair_mem (p : ℤ × ℤ) :
    pair p-pair (modPair p) ∈ vTwo.asIdeal := by
  have h0 := int_sub_mod_mem p.1
  have h1 := vTwo.asIdeal.mul_mem_right eta (int_sub_mod_mem p.2)
  convert vTwo.asIdeal.add_mem h0 h1 using 1 <;>
    simp only [pair, modPair] <;> ring

lemma pair_mul_sub_pairMul_mem (p q : ℤ × ℤ) :
    pair p*pair q-pair (pairMul p q) ∈ vTwo.asIdeal := by
  have heq : pair p*pair q-pair (pairMul p q) =
      algebraMap ℤ (𝓞 K28Cubic.K) (p.2*q.2)*(eta^2+9*eta+2) := by
    simp only [pair,pairMul,map_add,map_sub,map_mul,map_ofNat]
    ring
  rw [heq]
  exact vTwo.asIdeal.mul_mem_left _ etaQ_mem

lemma digit_sub_pair_mem (x : TwoRow) :
    TwoRow.digit x-pair (digitPair x) ∈ vTwo.asIdeal := by
  simpa only [digitPair,TwoRow.digit,pair] using pair_sub_modPair_mem (x.d0,x.d1)

lemma product_sub_pairProduct_mem (xs : List TwoRow) :
    TwoRow.rowsDigit xs-pair (pairProduct xs) ∈ vTwo.asIdeal := by
  induction xs with
  | nil => simp [TwoRow.rowsDigit,pairProduct,pair]
  | cons x xs ih =>
    have hx := digit_sub_pair_mem x
    have hmul : TwoRow.digit x*TwoRow.rowsDigit xs-
        pair (digitPair x)*pair (pairProduct xs) ∈ vTwo.asIdeal := by
      have heq : TwoRow.digit x*TwoRow.rowsDigit xs-
          pair (digitPair x)*pair (pairProduct xs) =
        (TwoRow.digit x-pair (digitPair x))*TwoRow.rowsDigit xs+
          pair (digitPair x)*(TwoRow.rowsDigit xs-pair (pairProduct xs)) := by ring
      rw [heq]
      exact vTwo.asIdeal.add_mem (vTwo.asIdeal.mul_mem_right _ hx)
        (vTwo.asIdeal.mul_mem_left _ ih)
    have hp := pair_mul_sub_pairMul_mem (digitPair x) (pairProduct xs)
    have hm := pair_sub_modPair_mem (pairMul (digitPair x) (pairProduct xs))
    convert vTwo.asIdeal.add_mem (vTwo.asIdeal.add_mem hmul hp) hm using 1 <;>
      simp only [TwoRow.rowsDigit,pairProduct,List.map_cons,List.prod_cons] <;> ring

lemma product_sub_square_mem (xs : List TwoRow) (r : ℤ × ℤ)
    (hr : pairProduct xs=modPair (pairMul r r)) :
    TwoRow.rowsDigit xs-(pair r)^2 ∈ vTwo.asIdeal := by
  have hp := product_sub_pairProduct_mem xs
  have hs : (pair r)^2-pair (pairMul r r) ∈ vTwo.asIdeal := by
    simpa only [pow_two] using pair_mul_sub_pairMul_mem r r
  have ht := pair_sub_modPair_mem (pairMul r r)
  have hp_mod : TwoRow.rowsDigit xs-pair (modPair (pairMul r r)) ∈ vTwo.asIdeal := by
    have heq := congrArg (fun z : ℤ × ℤ => TwoRow.rowsDigit xs-pair z) hr
    exact heq ▸ hp
  have hnegD : pair (modPair (pairMul r r))-pair (pairMul r r) ∈ vTwo.asIdeal := by
    simpa only [neg_sub] using vTwo.asIdeal.neg_mem ht
  have hnegS : pair (pairMul r r) - (pair r)^2 ∈ vTwo.asIdeal := by
    simpa only [neg_sub] using vTwo.asIdeal.neg_mem hs
  have hsum := vTwo.asIdeal.add_mem
    (vTwo.asIdeal.add_mem hp_mod hnegD) hnegS
  convert hsum using 1 <;> ring

lemma mul_inverse_mem (r s : ℤ × ℤ)
    (hrs : modPair (pairMul r s)=(1,0)) :
    pair r*pair s-(1:𝓞 K28Cubic.K) ∈ vTwo.asIdeal := by
  have hp := pair_mul_sub_pairMul_mem r s
  have ht := pair_sub_modPair_mem (pairMul r s)
  rw [hrs] at ht
  convert vTwo.asIdeal.add_mem hp ht using 1
  simp [pair]

end TwoResidue

open TwoResidue

def oneRowsProd (xs : List (ℤ × ℕ)) : List ℤ := xs.map (fun x => oneDigit x.1 x.2)

def TwoRow.rowsProd (xs : List TwoRow) : 𝓞 K28Cubic.K :=
  (xs.map (fun x => scaledFactor x.a x.n)).prod

def oneResidueProduct : List ℤ → ℤ
  | [] => 1
  | d::ds => (d%11)*oneResidueProduct ds%11

lemma int_one_sub_mod_mem (z : ℤ) :
    algebraMap ℤ (𝓞 K28Cubic.K) z-algebraMap ℤ _ (z%11) ∈ vOne.asIdeal := by
  have hd : (11:ℤ) ∣ z-z%11 := by
    rw [Int.emod_def z 11]
    exact ⟨z/11,by ring⟩
  simpa only [map_sub] using intOne_mem (z-z%11) hd

lemma one_product_sub_residue_mem (ds : List ℤ) :
    (ds.map (algebraMap ℤ (𝓞 K28Cubic.K))).prod-algebraMap ℤ _ (oneResidueProduct ds) ∈
      vOne.asIdeal := by
  induction ds with
  | nil => simp [oneResidueProduct]
  | cons d ds ih =>
    have hd := int_one_sub_mod_mem d
    have hm := int_one_sub_mod_mem ((d%11)*oneResidueProduct ds)
    have he : (algebraMap ℤ (𝓞 K28Cubic.K) d*
        (ds.map (algebraMap ℤ (𝓞 K28Cubic.K))).prod)-
        algebraMap ℤ _ ((d%11)*oneResidueProduct ds%11) =
        (algebraMap ℤ (𝓞 K28Cubic.K) d-algebraMap ℤ _ (d%11))*
          (ds.map (algebraMap ℤ (𝓞 K28Cubic.K))).prod+
        algebraMap ℤ _ (d%11)*((ds.map (algebraMap ℤ (𝓞 K28Cubic.K))).prod-
          algebraMap ℤ _ (oneResidueProduct ds))+
        (algebraMap ℤ _ ((d%11)*oneResidueProduct ds)-
          algebraMap ℤ _ ((d%11)*oneResidueProduct ds%11)) := by
        simp only [map_mul,map_sub,map_ofNat]
        ring
    simp only [oneResidueProduct,List.map_cons,List.prod_cons]
    rw [he]
    exact vOne.asIdeal.add_mem (vOne.asIdeal.add_mem
      (vOne.asIdeal.mul_mem_right _ hd) (vOne.asIdeal.mul_mem_left _ ih)) hm

lemma one_product_sub_square_mem (xs : List (ℤ × ℕ)) (r : ℤ)
    (hr : oneResidueProduct (oneRowsProd xs)=r*r%11) :
    (xs.map (fun x => algebraMap ℤ (𝓞 K28Cubic.K) (oneDigit x.1 x.2))).prod-
      (algebraMap ℤ _ r)^2 ∈ vOne.asIdeal := by
  have hp := one_product_sub_residue_mem (oneRowsProd xs)
  have hi := int_one_sub_mod_mem (r*r)
  rw [← hr] at hi
  convert vOne.asIdeal.sub_mem hp hi using 1 <;>
    simp only [oneRowsProd,List.map_map,Function.comp_def,map_mul,pow_two] <;> ring

lemma one_product_inverse_mem (r s : ℤ) (hr : r*s%11=1) :
    algebraMap ℤ (𝓞 K28Cubic.K) r*algebraMap ℤ _ s-1 ∈ vOne.asIdeal := by
  have hi := int_one_sub_mod_mem (r*s)
  rw [hr] at hi
  simpa only [map_mul,map_one] using hi

/-- One genuine degree-one normalized residue product. -/
lemma two_not_mem_vOne : (2 : 𝓞 K28Cubic.K) ∉ vOne.asIdeal := by
  intro h
  letI : vOne.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) := instOneLiesOver
  have hd := Elkies28.K28HenselBridge.int_pow_dvd_of_map_mem_pow
    (S := 𝓞 K28Cubic.K) (v := vOne) (p := 11) (a := 2) (n := 1)
    (hram := Eleven.vOne_ramification) (ha := by simpa using h)
  norm_num at hd

lemma two_not_mem_vTwo : (2 : 𝓞 K28Cubic.K) ∉ vTwo.asIdeal := by
  intro h
  letI : vTwo.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) := instTwoLiesOver
  have hd := Elkies28.K28HenselBridge.int_pow_dvd_of_map_mem_pow
    (S := 𝓞 K28Cubic.K) (v := vTwo) (p := 11) (a := 2) (n := 1)
    (hram := Eleven.vTwo_ramification) (ha := by simpa using h)
  norm_num at hd

lemma one_scaled_square (xs : List (ℤ × ℕ)) (r s : ℤ)
    (hr : oneResidueProduct (oneRowsProd xs)=r*r%11)
    (hrs : r*s%11=1) :
    IsSquare (algebraMap K28Cubic.K (New.LocField vOne)
      ((xs.map (fun x => scaledFactor x.1 x.2)).prod)) := by
  have h : IsSquare (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        ((xs.map (fun x => scaledFactor x.1 x.2)).prod))) := by
    simpa only [List.map_map,Function.comp_def] using
      isSquare_algebraMap_prod_of_row_certificates_residue vOne two_not_mem_vOne
        instOneLiesOver Eleven.vOne_ramification
        (xs.map (fun z => (scaledFactor z.1 z.2,0,
          algebraMap ℤ (𝓞 K28Cubic.K) (oneDigit z.1 z.2))))
        0 (algebraMap ℤ _ r) (algebraMap ℤ _ s) (one_product_inverse_mem r s hrs)
        (by simp [Function.comp_def,Function.comp_apply])
        (by simpa only [List.map_map,Function.comp_def,Function.comp_apply,pow_two] using
          one_product_sub_square_mem xs r hr)
        (by
          intro q hq
          simp only [List.mem_map] at hq
          obtain ⟨z,hz,rfl⟩ := hq
          simpa only [pow_zero,pow_one,one_mul,Nat.zero_add] using
            scaledFactor_one_sub_mem z.1 z.2)
  simpa only [← NumberField.RingOfIntegers.coe_eq_algebraMap] using h

lemma two_scaled_square (xs : List TwoRow) (half : ℕ) (r s : ℤ × ℤ)
    (hrow : ∀ x ∈ xs, x = twoRow x.a x.n)
    (hnorm : ∀ x ∈ xs,normCertificate x.a x.n)
    (hsum : (xs.map (fun x => x.e)).sum=2*half)
    (hr : pairProduct xs=modPair (pairMul r r))
    (hrs : modPair (pairMul r s)=(1,0)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField vTwo)
      (TwoRow.rowsProd xs)) := by
  have h : IsSquare (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (TwoRow.rowsProd xs))) := by
    simpa only [List.map_map,Function.comp_def,TwoRow.rowsProd] using
      isSquare_algebraMap_prod_of_row_certificates_residue vTwo two_not_mem_vTwo
        instTwoLiesOver Eleven.vTwo_ramification
        (xs.map (fun x => (scaledFactor x.a x.n,x.e,x.digit))) half (pair r) (pair s)
        (TwoResidue.mul_inverse_mem r s hrs)
        (by simpa only [List.map_map,Function.comp_def] using hsum)
        (by simpa only [List.map_map,Function.comp_def,TwoRow.rowsDigit,pow_two] using
          TwoResidue.product_sub_square_mem xs r hr)
        (by
          intro q hq
          simp only [List.mem_map] at hq
          obtain ⟨x,hx,rfl⟩ := hq
          have hval := twoRow_mem x.a x.n (hnorm x hx)
          have he : (twoRow x.a x.n).e = x.e :=
            congrArg (fun y : TwoRow => y.e) (hrow x hx).symm
          have hd : (twoRow x.a x.n).digit = x.digit :=
            congrArg (fun y : TwoRow => y.digit) (hrow x hx).symm
          dsimp only at hval ⊢
          rw [he, hd] at hval
          exact hval)
  simpa only [← NumberField.RingOfIntegers.coe_eq_algebraMap] using h

#print sig one_scaled_square
#print sig two_scaled_square
#print axioms one_scaled_square
#print axioms two_scaled_square

end
end Elkies28.ElevenFibreFinal
