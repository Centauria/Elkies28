import K28Small48463Simple
import LocalProductCertificate

open Polynomial NumberField IsDedekindDomain
open Elkies28.K28HenselBridge Elkies28.K28KummerWitnessData

namespace Elkies28.K28Small48463.UniformizerSquare

open New Elkies28.PositivityScout

variable (v : FinPlace K28Cubic.K)

/-- Odd-local square normalization by an even power of a genuine integral
uniformizer.  Unlike the unramified rational-prime version, this works at any
ramification index. -/
theorem isSquare_algebraMap_of_uniformizer_pow_normalized_residue
    (h2 : (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (pi r s u : 𝓞 K28Cubic.K) (half : ℕ)
    (hpi0 : pi ≠ 0) (hpi : v.intValuation pi = WithZero.exp (-1))
    (hrs : r * s - 1 ∈ v.asIdeal)
    (hu : u - pi ^ (2 * half) * (r * r) ∈ v.asIdeal ^ (2 * half + 1)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K u)) := by
  have hr : r ∉ v.asIdeal := by
    intro hr
    have hmem := v.asIdeal.sub_mem hrs (v.asIdeal.mul_mem_left s hr)
    have hone : (1 : 𝓞 K28Cubic.K) ∈ v.asIdeal := by
      simpa [mul_comm s r] using v.asIdeal.neg_mem hmem
    exact v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem hone isUnit_one)
  have hr0 : r ≠ 0 := by
    intro hr0
    apply hr
    rw [hr0]
    exact Ideal.zero_mem _
  have hrv : v.intValuation r = 1 := v.intValuation_eq_one_iff.mpr hr
  have hpival : ∀ e : ℕ, v.intValuation (pi ^ e) = WithZero.exp (-(e : ℤ)) := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
        simp only [pow_succ, map_mul, ih, hpi, Nat.cast_add, Nat.cast_one]
        rw [← WithZero.exp_add]
        congr 1
        omega
  have hpow0 : pi ^ (2 * half) ≠ 0 := pow_ne_zero _ hpi0
  have hy0 : pi ^ (2 * half) * (r * r) ≠ 0 :=
    mul_ne_zero hpow0 (mul_ne_zero hr0 hr0)
  have hyval : v.intValuation (pi ^ (2 * half) * (r * r)) =
      WithZero.exp (-((2 * half : ℕ) : ℤ)) := by
    rw [map_mul, hpival, map_mul, hrv]
    simp
  have hnorm := isSquare_algebraMap_div_of_mem_pow_of_exact_intValuation
    v h2 u (pi ^ (2 * half) * (r * r)) 1 (2 * half)
    (by omega) hy0 hyval (by simpa [Nat.add_comm] using hu)
  have hysquare : IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (pi ^ (2 * half) * (r * r)))) := by
    refine ⟨algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (pi ^ half * r)), ?_⟩
    simp only [map_mul, map_pow]
    rw [show 2 * half = half + half by omega, pow_add]
    ring
  have hprod := hnorm.mul hysquare
  have hy0' : algebraMap (𝓞 K28Cubic.K) K28Cubic.K
      (pi ^ (2 * half) * (r * r)) ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 K28Cubic.K) K28Cubic.K).ne hy0
  have hy0'' : algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (pi ^ (2 * half) * (r * r))) ≠ 0 :=
    (algebraMap K28Cubic.K (New.LocField v)).injective.ne hy0'
  rw [← div_mul_cancel₀
    (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K u)) hy0'']
  simpa only [map_div₀] using hprod

/-- Aggregate row certificates at a true uniformizer, with an invertible
square product residue. -/
theorem isSquare_algebraMap_prod_of_row_certificates_uniformizer_residue
    (h2 : (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (pi : 𝓞 K28Cubic.K) (hpi0 : pi ≠ 0) (hpimem : pi ∈ v.asIdeal)
    (hpi : v.intValuation pi = WithZero.exp (-1))
    (xs : List (𝓞 K28Cubic.K × ℕ × 𝓞 K28Cubic.K))
    (half : ℕ) (r s : 𝓞 K28Cubic.K)
    (hrs : r * s - 1 ∈ v.asIdeal)
    (hsum : (xs.map fun q => q.2.1).sum = 2 * half)
    (hdigits : (xs.map fun q => q.2.2).prod - r * r ∈ v.asIdeal)
    (hxs : ∀ q ∈ xs, q.1 - pi ^ q.2.1 * q.2.2 ∈
      v.asIdeal ^ (q.2.1 + 1)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (xs.map fun q => q.1).prod)) := by
  apply isSquare_algebraMap_of_uniformizer_pow_normalized_residue
    v h2 pi r s _ half hpi0 hpi hrs
  have h := prod_sub_pow_sum_mul_prod_mem xs hpimem hxs
  have hpiE : pi ^ (2 * half) ∈ v.asIdeal ^ (2 * half) :=
    Ideal.pow_mem_pow hpimem _
  have hcorr : pi ^ (2 * half) *
      ((xs.map fun q => q.2.2).prod - r * r) ∈ v.asIdeal ^ (2 * half + 1) := by
    have hm := Ideal.mul_mem_mul hpiE hdigits
    simpa only [pow_succ, pow_one] using hm
  have hout := (v.asIdeal ^ (2 * half + 1)).add_mem (by simpa only [hsum] using h) hcorr
  convert hout using 1 <;> ring

#print axioms isSquare_algebraMap_of_uniformizer_pow_normalized_residue
#print axioms isSquare_algebraMap_prod_of_row_certificates_uniformizer_residue

end Elkies28.K28Small48463.UniformizerSquare

namespace Elkies28.K28Small48463.Ramified.Prime48463Root5956

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RepeatedRoots
open Elkies28.K28Small48463.Simple.Prime48463Root36551

abbrev R := 𝓞 K28Cubic.K

local notation "z" => algebraMap ℤ R

local instance : Fact (Nat.Prime 48463) := ⟨by norm_num⟩

/-- The genuine maximal-order prime attached to the repeated factor θ - 5956. -/
noncomputable def w : HeightOneSpectrum R :=
  Elkies28.RepeatedFibre.w 48463 5956 hA hC
    Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent

lemma w_eq_span : w.asIdeal =
    Ideal.span {(48463 : R), aeval theta (Elkies28.RepeatedFibre.Qr 5956)} := by
  exact Elkies28.RepeatedFibre.w_eq_span 48463 5956 hA hC
    Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent

lemma w_ramification : w.asIdeal.ramificationIdx ℤ = 2 := by
  exact Elkies28.RepeatedFibre.w_ramification 48463 5956 hA hC
    Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent hr

lemma w_liesOver : w.asIdeal.LiesOver (Ideal.span {(48463 : ℤ)}) := by
  exact (Elkies28.RepeatedFibre.ramifiedPrime 48463 5956 hA hC
    Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent).2.2

local instance : w.asIdeal.LiesOver (Ideal.span {(48463 : ℤ)}) := w_liesOver

lemma prime_mem : w.asIdeal ∈ (Ideal.span {(48463 : ℤ)}).primesOver R := by
  exact (Elkies28.RepeatedFibre.ramifiedPrime 48463 5956 hA hC
    Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent).2

/-- An explicit integral uniformizer, not the rational prime 48463. -/
def pi : R := aeval theta (Elkies28.RepeatedFibre.Qr 5956)

lemma pi_eq : pi = theta - z 5956 := by
  simp [pi, Elkies28.RepeatedFibre.Qr, map_ofNat]

lemma pi_mem : pi ∈ w.asIdeal := by
  rw [w_eq_span]
  exact Ideal.subset_span (by simp [pi])

lemma p_mem_sq : (48463 : R) ∈ w.asIdeal ^ 2 := by
  have hle := Ideal.le_pow_ramificationIdx
    (p := Ideal.span {(48463 : ℤ)}) (P := w.asIdeal)
  have he : (Ideal.span {(48463 : ℤ)}).ramificationIdx' w.asIdeal = 2 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (by simp), w_ramification]
  rw [he] at hle
  apply hle
  rw [Ideal.map_span]
  exact Ideal.subset_span (by simp)

lemma pi_not_mem_sq : pi ∉ w.asIdeal ^ 2 := by
  intro hq
  have hspan : Ideal.span {(48463 : R), pi} ≤ w.asIdeal ^ 2 := by
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact p_mem_sq
    · exact hq
  have hle : w.asIdeal ≤ w.asIdeal ^ 2 := w_eq_span ▸ hspan
  exact (Ideal.pow_lt_self w.asIdeal w.ne_bot w.isPrime.ne_top 2 (by omega)).2 hle

lemma pi_ne_zero : pi ≠ 0 := by
  intro h0
  apply pi_not_mem_sq
  rw [h0]
  exact Ideal.zero_mem _

lemma pi_intValuation : w.intValuation pi = WithZero.exp (-1) := by
  apply Elkies28.ParityCertificate.intValuation_eq_exp_neg_of_mem_pow_not_mem_pow_succ
    w pi_ne_zero (n := 1)
  · simpa using pi_mem
  · simpa using pi_not_mem_sq

lemma two_not_mem : (2 : R) ∉ w.asIdeal := by
  intro hm
  have hu : (2 : ℤ) ∈ Ideal.under ℤ w.asIdeal :=
    (Ideal.mem_under ℤ w.asIdeal).2 (by simpa using hm)
  rw [← Ideal.LiesOver.over (p := Ideal.span {(48463 : ℤ)}) (P := w.asIdeal),
    Ideal.mem_span_singleton] at hu
  norm_num at hu

lemma int_mem_of_dvd (a : ℤ) (h : (48463 : ℤ) ∣ a) : z a ∈ w.asIdeal := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_self (n := 2) (by omega) p_mem_sq)

lemma int_mem_sq_of_dvd (a : ℤ) (h : (48463 : ℤ) ∣ a) : z a ∈ w.asIdeal ^ 2 := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul]
  norm_num
  exact Ideal.mul_mem_right _ _ p_mem_sq

/-- Evaluation at θ = 5956 modulo π²; this is the constant coefficient in
`integralFactor = constant - (n+1) * π`. -/
def linearValue (x : ℤ × ℕ) : ℤ :=
  x.1 * K28Cubic.c1 - ((x.2 : ℤ) + 1) * (K28Cubic.k + 5956)

/-- Only the possible simple π-power needs removing.  A higher row would have
zero residue and is rejected by the final nonzero square-residue certificate. -/
def rowExponent (x : ℤ × ℕ) : ℕ :=
  if (48463 : ℤ) ∣ linearValue x then 1 else 0

/-- At a unit row this is the constant residue; at a π-row it is the slope. -/
def rowDigit (x : ℤ × ℕ) : ℤ :=
  if (48463 : ℤ) ∣ linearValue x then -((x.2 : ℤ) + 1) else linearValue x

def chunkStats (xs : List (ℤ × ℕ)) : ℕ × ZMod 48463 :=
  ((xs.map rowExponent).sum, (xs.map fun x => (rowDigit x : ZMod 48463)).prod)

def chunksStats (xss : List (List (ℤ × ℕ))) : ℕ × ZMod 48463 :=
  ((xss.map fun xs => (chunkStats xs).1).sum, (xss.map fun xs => (chunkStats xs).2).prod)

private theorem chunksStats_flatten (xss : List (List (ℤ × ℕ))) :
    chunksStats xss = chunkStats xss.flatten := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    apply Prod.ext
    · simpa only [chunksStats, chunkStats, List.map_cons, List.sum_cons, List.flatten_cons,
        List.map_append, List.sum_append] using
        congrArg (fun e : ℕ × ZMod 48463 => (xs.map rowExponent).sum + e.1) ih
    · simpa only [chunksStats, chunkStats, List.map_cons, List.prod_cons, List.flatten_cons,
        List.map_append, List.prod_append] using
        congrArg (fun d : ℕ × ZMod 48463 => (chunkStats xs).2 * d.2) ih

private theorem row_mem (x : ℤ × ℕ) :
    integralFactor x.1 x.2 - pi ^ rowExponent x * z (rowDigit x) ∈
      w.asIdeal ^ (rowExponent x + 1) := by
  let a : ℤ := x.1 * K28Cubic.c1 - ((x.2 : ℤ) + 1) * K28Cubic.k
  let b : ℤ := -((x.2 : ℤ) + 1)
  have hfactor : integralFactor x.1 x.2 = z (linearValue x) + z b * pi := by
    rw [Elkies28.K28Small48463.Simple.Prime48463Root36551.integralFactor_eq_linear]
    change z a + z b * theta = z (linearValue x) + z b * pi
    rw [pi_eq, show linearValue x = a + b * 5956 by
      dsimp [linearValue, a, b]; ring, map_add, map_mul]
    ring
  by_cases hp : (48463 : ℤ) ∣ linearValue x
  · have heq : integralFactor x.1 x.2 - pi ^ rowExponent x * z (rowDigit x) =
        z (linearValue x) := by
      rw [hfactor]
      simp only [rowExponent, rowDigit, hp, if_true, pow_one]
      change z (linearValue x) + z b * pi - pi * z b = z (linearValue x)
      ring
    rw [heq]
    simpa [rowExponent, hp] using int_mem_sq_of_dvd (linearValue x) hp
  · have heq : integralFactor x.1 x.2 - pi ^ rowExponent x * z (rowDigit x) =
        z b * pi := by
      rw [hfactor]
      simp [rowExponent, rowDigit, hp]
    rw [heq]
    simpa [rowExponent, hp] using Ideal.mul_mem_left w.asIdeal (z b) pi_mem

private theorem digit_prod_sub_mem (xs : List (ℤ × ℕ)) (u : ℤ)
    (h : (chunkStats xs).2 = (u : ZMod 48463)) :
    (xs.map (fun x => z (rowDigit x))).prod - z u ∈ w.asIdeal := by
  have hCast : (Int.castRingHom (ZMod 48463)) (xs.map rowDigit).prod =
      (chunkStats xs).2 := by
    rw [map_list_prod, List.map_map]
    rfl
  have hEq : (((xs.map rowDigit).prod : ℤ) : ZMod 48463) = (u : ZMod 48463) :=
    hCast.trans h
  have hd : (48463 : ℤ) ∣ (xs.map rowDigit).prod - u :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub u ((xs.map rowDigit).prod) 48463).mp hEq.symm
  simpa only [map_sub, map_list_prod, List.map_map, Function.comp_def] using int_mem_of_dvd _ hd

/-- Remove the even power of the true repeated-place uniformizer π and apply
Hensel lifting to the invertible square residue. -/
theorem isSquare_of_chunksStats (xss : List (List (ℤ × ℕ))) (half : ℕ) (r s : ℤ)
    (hrs : (48463 : ℤ) ∣ r * s - 1)
    (h : chunksStats xss = (2 * half, ((r * r : ℤ) : ZMod 48463))) :
    IsSquare (algebraMap K28Cubic.K (New.LocField w)
      (algebraMap R K28Cubic.K (integralProduct xss.flatten))) := by
  let f (x : ℤ × ℕ) : R × ℕ × R := (integralFactor x.1 x.2, rowExponent x, z (rowDigit x))
  let rows := xss.flatten.map f
  have hStats := (chunksStats_flatten xss).symm.trans h
  have hRows : ∀ x ∈ rows, x.1 - pi ^ x.2.1 * x.2.2 ∈ w.asIdeal ^ (x.2.1 + 1) := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact row_mem y
  have hSum : (rows.map fun x => x.2.1).sum = 2 * half := by
    simpa only [rows, List.map_map, Function.comp_def, f, chunkStats] using congrArg Prod.fst hStats
  have hResidue : (rows.map fun x => x.2.2).prod - z r * z r ∈ w.asIdeal := by
    have hd := digit_prod_sub_mem xss.flatten (r * r) (congrArg Prod.snd hStats)
    simpa only [rows, List.map_map, Function.comp_def, f, map_mul] using hd
  have hInv : z r * z s - 1 ∈ w.asIdeal := by
    simpa only [map_sub, map_mul, map_one] using int_mem_of_dvd _ hrs
  have hs := Elkies28.K28Small48463.UniformizerSquare.isSquare_algebraMap_prod_of_row_certificates_uniformizer_residue
    w two_not_mem pi pi_ne_zero pi_mem pi_intValuation rows half (z r) (z s)
    hInv hSum hResidue hRows
  simpa only [rows, List.map_map, Function.comp_def, f, integralProduct] using hs

#print axioms w_ramification
#print axioms pi_intValuation
#print axioms isSquare_of_chunksStats

end
end Elkies28.K28Small48463.Ramified.Prime48463Root5956
