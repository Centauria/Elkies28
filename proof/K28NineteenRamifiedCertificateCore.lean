import K28NineteenPrimes
import K28NineteenUniformizerSquare
import Delta19Root15Evenness
import DeltaTransport

open Polynomial NumberField IsDedekindDomain
open Elkies28.K28KummerWitnessData Elkies28.K28Evenness.Delta19SmallPrimes
open Elkies28.ValuationCompleteness.Delta17 Elkies28.IntermediatePrimes

namespace Elkies28.K28Nineteen.Ramified

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28Evenness.Prime19Root15

abbrev R := 𝓞 K28Cubic.K

local notation "z" => algebraMap ℤ R

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The true prime associated with repeated delta-root one has pi=delta-1. -/
noncomputable def w : HeightOneSpectrum R := Elkies28.K28Nineteen.ramified

local instance : w.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}) :=
  Elkies28.K28Nineteen.ramified_liesOver

lemma w_ramification : w.asIdeal.ramificationIdx ℤ = 2 :=
  Elkies28.K28Nineteen.ramified_ramification

/-- The uniformizer is δ−1. The given Kummer–Dedekind generator is δ+18,
which differs by 19; the two generate the same ideal together with 19. -/
def pi : R := delta - 1

lemma w_eq_span : w.asIdeal = Ideal.span {(19 : R), pi} := by
  have hq : aeval delta q1 = pi + 19 := by
    simp only [q1, map_add, aeval_X, map_ofNat, pi]
    ring
  change v19DeltaRoot1.asIdeal = _
  rw [v19DeltaRoot1_asIdeal, hq]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · have hp := Ideal.sub_mem (Ideal.span {(19 : R), pi + 19})
        (Ideal.subset_span (by simp : pi + 19 ∈ ({19, pi + 19} : Set R)))
        (Ideal.subset_span (by simp : (19 : R) ∈ ({19, pi + 19} : Set R)))
      simpa only [SetLike.mem_coe, add_sub_cancel_right] using hp

lemma pi_mem : pi ∈ w.asIdeal := by
  rw [w_eq_span]
  exact Ideal.subset_span (by simp)

lemma nineteen_mem_sq : (19 : R) ∈ w.asIdeal ^ 2 := by
  have hle := Ideal.le_pow_ramificationIdx'
    (p := Ideal.span {(19 : ℤ)}) (P := w.asIdeal)
  have he : (Ideal.span {(19 : ℤ)}).ramificationIdx' w.asIdeal = 2 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (by simp), w_ramification]
  rw [he] at hle
  apply hle
  rw [Ideal.map_span]
  exact Ideal.subset_span (by simp)

lemma nineteen_mem : (19 : R) ∈ w.asIdeal :=
  Ideal.pow_le_self (n := 2) (by omega) nineteen_mem_sq

lemma pi_not_mem_sq : pi ∉ w.asIdeal ^ 2 := by
  intro hq
  have hspan : Ideal.span {(19 : R), pi} ≤ w.asIdeal ^ 2 := by
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact nineteen_mem_sq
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
  have hz : (2 : ℤ) ∈ Ideal.under ℤ w.asIdeal :=
    (Ideal.mem_under ℤ w.asIdeal).2 (by simpa using hm)
  rw [← Ideal.LiesOver.over (p := Ideal.span {(19 : ℤ)}) (P := w.asIdeal),
    Ideal.mem_span_singleton] at hz
  norm_num at hz

/-- Exact second and third integer coefficients of the shifted delta cubic. -/
def deltaM : ℤ := (1 + deltaB + deltaA + deltaC) / 19
def deltaN : ℤ := (3 + 2 * deltaB + deltaA) / 19
def deltaC2 : ℤ := 3 + deltaB

lemma deltaM_mod_ne : ¬(19 : ℤ) ∣ deltaM := by decide +kernel

lemma pi_cubic : (19 : R) * z deltaM + (19 : R) * z deltaN * pi +
    z deltaC2 * pi ^ 2 + pi ^ 3 = 0 := by
  have ha : aeval delta deltaPoly = 0 := by
    rw [← minpoly_delta]
    exact minpoly.aeval ℤ delta
  have h : delta ^ 3 + z deltaB * delta ^ 2 + z deltaA * delta + z deltaC = 0 := by
    simpa only [deltaPoly, map_add, map_mul, map_pow, aeval_X, aeval_C] using ha
  rw [show delta = 1 + pi by unfold pi; ring] at h
  have hm : (19 : ℤ) * deltaM = 1 + deltaB + deltaA + deltaC := by decide +kernel
  have hn : (19 : ℤ) * deltaN = 3 + 2 * deltaB + deltaA := by decide +kernel
  change z 19 * z deltaM + z 19 * z deltaN * pi + z deltaC2 * pi ^ 2 + pi ^ 3 = 0
  rw [← map_mul, ← map_mul, hm, hn]
  simp only [deltaC2, map_add, map_mul, map_one, map_ofNat]
  linear_combination h

/-- For b=-(n+1), these are globally integral: no row-specific division
assumption is hidden in the certificate. -/
def rowL (a : ℤ) (n : ℕ) : ℤ :=
  let b : ℤ := -((n : ℤ) + 1)
  transportD * a * K28Cubic.c1 + b * (transportD * K28Cubic.k + transportC0 + transportC1 + 1)

def rowB (_a : ℤ) (n : ℕ) : ℤ :=
  let b : ℤ := -((n : ℤ) + 1)
  b * (transportC1 + 2)

lemma rowL_eq (a : ℤ) (n : ℕ) : rowL a n = 19 * (rowL a n / 19) := by
  have hc : (19 : ℤ) ∣ K28Cubic.c1 := by norm_num [K28Cubic.c1]
  have ht : (19 : ℤ) ∣ transportD * K28Cubic.k + transportC0 + transportC1 + 1 := by
    norm_num [transportD, K28Cubic.k, transportC0, transportC1]
  have hd : (19 : ℤ) ∣ rowL a n := by
    exact (hc.mul_left (transportD * a)).add (ht.mul_left (-((n : ℤ) + 1)))
  rw [mul_comm]
  exact (Int.ediv_mul_cancel hd).symm

lemma rowB_eq (a : ℤ) (n : ℕ) : rowB a n = 19 * (rowB a n / 19) := by
  have ht : (19 : ℤ) ∣ transportC1 + 2 := by norm_num [transportC1]
  have hd : (19 : ℤ) ∣ rowB a n := ht.mul_left (-((n : ℤ) + 1))
  rw [mul_comm]
  exact (Int.ediv_mul_cancel hd).symm

def rowM (a : ℤ) (n : ℕ) : ℤ := rowL a n / 19
def rowT (a : ℤ) (n : ℕ) : ℤ := rowB a n / 19
def rowK (a : ℤ) (n : ℕ) : ℤ := deltaM * rowT a n - rowM a n * deltaN
def rowQ0 (a : ℤ) (n : ℕ) : ℤ :=
  deltaM * (deltaM * (-((n : ℤ) + 1)) - rowM a n * deltaC2) - 19 * deltaN * rowK a n
def rowQ1 (a : ℤ) (n : ℕ) : ℤ := -deltaM * rowM a n - deltaC2 * rowK a n

/-- The global scale M^2*D is removed as an even power after aggregation. -/
def scale : ℤ := deltaM ^ 2 * transportD

def scaledFactor (a : ℤ) (n : ℕ) : R := z scale * integralFactor a n

lemma scale_integralFactor_linear (a : ℤ) (n : ℕ) :
    z transportD * integralFactor a n =
      z (rowL a n) + z (rowB a n) * pi + z (-((n : ℤ) + 1)) * pi ^ 2 := by
  rw [K28Evenness.Prime19Root15.integralFactor_eq_linear]
  have ht : z transportD * theta = z transportC0 + z transportC1 * delta + delta ^ 2 :=
    integral_delta_transport
  calc
    _ = z transportD * z (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k) +
        z (-((n : ℤ) + 1)) * (z transportD * theta) := by ring
    _ = _ := by
      rw [ht]
      simp only [rowL, rowB, pi, map_add, map_mul, map_sub, map_neg, map_one, map_ofNat]
      ring

lemma scaledFactor_expansion (a : ℤ) (n : ℕ) :
    scaledFactor a n = pi ^ 2 * z (rowQ0 a n) + pi ^ 3 * z (rowQ1 a n) -
      pi ^ 4 * z (rowK a n) := by
  have hL : rowL a n = 19 * rowM a n := rowL_eq a n
  have hB : rowB a n = 19 * rowT a n := rowB_eq a n
  have hscale : scaledFactor a n = z (deltaM ^ 2) *
      (z (rowL a n) + z (rowB a n) * pi + z (-((n : ℤ) + 1)) * pi ^ 2) := by
    rw [← scale_integralFactor_linear a n, scaledFactor, scale, map_mul, mul_assoc]
  rw [hscale, hL, hB]
  have hk : z (rowK a n) = z deltaM * z (rowT a n) - z (rowM a n) * z deltaN := by
    simp only [rowK, map_sub, map_mul]
  simp only [rowQ0, rowQ1, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, hk]
  linear_combination (z deltaM * z (rowM a n) +
    (z deltaM * z (rowT a n) - z (rowM a n) * z deltaN) * pi) * pi_cubic

def rowExponent (x : ℤ × ℕ) : ℕ := if (19 : ℤ) ∣ rowQ0 x.1 x.2 then 3 else 2

def rowDigit (x : ℤ × ℕ) : ℤ :=
  if (19 : ℤ) ∣ rowQ0 x.1 x.2 then rowQ1 x.1 x.2 else rowQ0 x.1 x.2

def chunkStats (xs : List (ℤ × ℕ)) : ℕ × ZMod 19 :=
  ((xs.map rowExponent).sum, (xs.map fun x => (rowDigit x : ZMod 19)).prod)

def chunksStats (xss : List (List (ℤ × ℕ))) : ℕ × ZMod 19 :=
  ((xss.map fun xs => (chunkStats xs).1).sum, (xss.map fun xs => (chunkStats xs).2).prod)

private theorem chunksStats_flatten (xss : List (List (ℤ × ℕ))) :
    chunksStats xss = chunkStats xss.flatten := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    apply Prod.ext
    · simpa only [chunksStats, chunkStats, List.map_cons, List.sum_cons, List.flatten_cons,
        List.map_append, List.sum_append] using
        congrArg (fun e : ℕ × ZMod 19 => (xs.map rowExponent).sum + e.1) ih
    · simpa only [chunksStats, chunkStats, List.map_cons, List.prod_cons, List.flatten_cons,
        List.map_append, List.prod_append] using
        congrArg (fun d : ℕ × ZMod 19 => (chunkStats xs).2 * d.2) ih

private theorem row_mem (x : ℤ × ℕ) :
    scaledFactor x.1 x.2 - pi ^ rowExponent x * z (rowDigit x) ∈
      w.asIdeal ^ (rowExponent x + 1) := by
  rw [scaledFactor_expansion]
  by_cases h0 : (19 : ℤ) ∣ rowQ0 x.1 x.2
  · simp only [rowExponent, rowDigit, if_pos h0]
    obtain ⟨t, ht⟩ := h0
    have heq : pi ^ 2 * z (rowQ0 x.1 x.2) + pi ^ 3 * z (rowQ1 x.1 x.2) -
        pi ^ 4 * z (rowK x.1 x.2) - pi ^ 3 * z (rowQ1 x.1 x.2) =
        z t * ((19 : R) * pi ^ 2) - z (rowK x.1 x.2) * pi ^ 4 := by
      rw [ht, map_mul, map_ofNat]
      ring
    rw [heq]
    have hpp : (19 : R) * pi ^ 2 ∈ w.asIdeal ^ 4 := by
      rw [show 4 = 2 + 2 by decide, pow_add]
      exact Ideal.mul_mem_mul nineteen_mem_sq (Ideal.pow_mem_pow pi_mem 2)
    have hp4 : pi ^ 4 ∈ w.asIdeal ^ 4 := Ideal.pow_mem_pow pi_mem 4
    exact (w.asIdeal ^ 4).sub_mem (Ideal.mul_mem_left _ (z t) hpp)
      (Ideal.mul_mem_left _ (z (rowK x.1 x.2)) hp4)
  · simp only [rowExponent, rowDigit, if_neg h0]
    have heq : pi ^ 2 * z (rowQ0 x.1 x.2) + pi ^ 3 * z (rowQ1 x.1 x.2) -
        pi ^ 4 * z (rowK x.1 x.2) - pi ^ 2 * z (rowQ0 x.1 x.2) =
        z (rowQ1 x.1 x.2) * pi ^ 3 - z (rowK x.1 x.2) * pi ^ 4 := by ring
    rw [heq]
    have hp3 : pi ^ 3 ∈ w.asIdeal ^ 3 := Ideal.pow_mem_pow pi_mem 3
    have hp4 : pi ^ 4 ∈ w.asIdeal ^ 3 := Ideal.pow_le_pow_right (by omega)
      (Ideal.pow_mem_pow pi_mem 4)
    exact (w.asIdeal ^ 3).sub_mem (Ideal.mul_mem_left _ _ hp3) (Ideal.mul_mem_left _ _ hp4)

private theorem digit_prod_sub_mem (xs : List (ℤ × ℕ)) (u : ℤ)
    (h : (chunkStats xs).2 = (u : ZMod 19)) :
    (xs.map (fun x => z (rowDigit x))).prod - z u ∈ w.asIdeal := by
  have hCast : (Int.castRingHom (ZMod 19)) (xs.map rowDigit).prod = (chunkStats xs).2 := by
    rw [map_list_prod, List.map_map]
    rfl
  have hEq : (((xs.map rowDigit).prod : ℤ) : ZMod 19) = (u : ZMod 19) := hCast.trans h
  have hd : (19 : ℤ) ∣ (xs.map rowDigit).prod - u :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub u ((xs.map rowDigit).prod) 19).mp hEq.symm
  obtain ⟨c, hc⟩ := hd
  have hm : z ((xs.map rowDigit).prod - u) ∈ w.asIdeal := by
    rw [hc, map_mul, map_ofNat]
    exact w.asIdeal.mul_mem_right (z c) nineteen_mem
  simpa only [map_sub, map_list_prod, List.map_map, Function.comp_def] using hm

private lemma prod_const_mul (c : R) (xs : List R) :
    (xs.map fun x => c * x).prod = c ^ xs.length * xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, pow_succ]; ring

lemma scale_ne_zero : z scale ≠ 0 := by
  have hz : z scale ≠ z 0 := (algebraMap ℤ R).injective_int.ne (by decide +kernel)
  simpa only [map_zero] using hz

/-- Aggregate the exact second/third-order certificates, remove both the even
pi power and the even power of the global scale, then apply odd Hensel. -/
theorem isSquare_of_chunksStats (xss : List (List (ℤ × ℕ))) (half lengthHalf : ℕ)
    (r s : ℤ) (hrs : (19 : ℤ) ∣ r * s - 1)
    (h : chunksStats xss = (2 * half, ((r * r : ℤ) : ZMod 19)))
    (hlength : xss.flatten.length = 2 * lengthHalf) :
    IsSquare (algebraMap K28Cubic.K (New.LocField w)
      (algebraMap R K28Cubic.K (integralProduct xss.flatten))) := by
  let f (x : ℤ × ℕ) : R × ℕ × R := (scaledFactor x.1 x.2, rowExponent x, z (rowDigit x))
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
    obtain ⟨c, hc⟩ := hrs
    have hm : z (r * s - 1) ∈ w.asIdeal := by
      rw [hc, map_mul, map_ofNat]
      exact w.asIdeal.mul_mem_right (z c) nineteen_mem
    simpa only [map_sub, map_mul, map_one] using hm
  have hs := UniformizerSquare.isSquare_algebraMap_prod_of_row_certificates_uniformizer_residue
    w two_not_mem pi pi_ne_zero pi_mem pi_intValuation rows half (z r) (z s)
    hInv hSum hResidue hRows
  have hprod : (rows.map fun x => x.1).prod =
      z scale ^ (2 * lengthHalf) * integralProduct xss.flatten := by
    have hc := prod_const_mul (z scale) (xss.flatten.map fun x => integralFactor x.1 x.2)
    simpa only [rows, f, scaledFactor, List.map_map, Function.comp_def, List.length_map,
      hlength, integralProduct] using hc
  rw [hprod] at hs
  exact UniformizerSquare.isSquare_of_scaled_square w (z scale) scale_ne_zero _ lengthHalf hs

#print axioms w_ramification
#print axioms pi_intValuation
#print axioms pi_cubic
#print axioms isSquare_of_chunksStats

end
end Elkies28.K28Nineteen.Ramified
