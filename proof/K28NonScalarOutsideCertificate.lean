import K28ValuationAtoms
import K28AbsNormCount
import K28NormParityPrime
import K28LinearFactorNorm
import K28SmallBadLocalization
import K28LocalizedPrincipalRelations

/-!
# Reusable outside-prime certificates for non-scalar principal rows

The main interface needs only an exact absolute norm of the *integral scaled*
principal ideal, actual selected-prime/datum identifications, scaled membership
at those datums, non-divisibility of the linear coefficient, and a rational-prime
cover of the norm.  A second interface derives the datum memberships from root
congruences and the *algebraic* norm.  These two norm inputs are deliberately
separate.

The selected family can be any actual family of height-one primes.  No raw-label
injectivity, global ordinary-prime injectivity, integral-kernel exactness, class
group presentation completeness, GRH, or ordinary mod-two generation is used.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28NonScalarOutsideCertificate
noncomputable section
open scoped Classical

open Elkies28.K28PrimeThree Elkies28.K28CompactRoot Elkies28.K28CompactRoot.RawRoot
open Elkies28.K28RawPrincipalRelations Elkies28.K28LocalizedRawRelations
open Elkies28.K28ValuationAtoms Elkies28.K28RootDatum
open Elkies28.K28LinearFactorNorm Elkies28.K28LocalizedMod2Characters
open Elkies28.K28LocalizedPrincipalRelations Elkies28.K28TwoLocal
open Elkies28.K28SmallLocalization Elkies28.FactorRingTransport
open Elkies28.K28NormParity Elkies28.K28AbsNormCount

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The below-prime semantics is an actual under-ideal statement, not a raw-column
index assertion. -/
theorem under_eq_span_below (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    v.asIdeal.under ℤ = Ideal.span {(below v : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

/-- Integral scaled non-membership gives exact zero valuation. -/
theorem scaledRawExponents_eq_zero_of_not_mem (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hm : Elkies28.K28RowSixteen.scaledRaw a b ∉ v.asIdeal) :
    scaledRawExponents a b hab v = 0 := by
  rw [scaledRawExponents_apply, FractionalIdeal.coeIdeal_span_singleton]
  exact count_spanSingleton_algebraMap_eq_zero_of_notMem v hm

/-- A prime not dividing the exact absolute norm of the integral scaled principal
ideal has zero scaled valuation. -/
theorem scaledRawExponents_eq_zero_of_not_dvd_absNorm (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (N : ℕ) (habsNorm : (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm = N)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ)
    (hunder : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)}) (hp : ¬p ∣ N) :
    scaledRawExponents a b hab v = 0 := by
  rw [scaledRawExponents_apply, FractionalIdeal.coeIdeal_span_singleton]
  exact count_spanSingleton_algebraMap_eq_zero_of_not_dvd_absNorm v p hunder
    (by rw [habsNorm]; exact hp)

/-- The fixed leading-coefficient correction vanishes above a rational prime not
dividing `c1`.  The cubic absolute-norm power is proved, not inferred from a raw
valuation identity. -/
theorem count_c1Unit_zero_of_not_dvd (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ)
    (hunder : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)})
    (hp : ¬p ∣ K28Cubic.c1.natAbs) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (c1Unit : K28Cubic.K)) = 0 := by
  change FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (K28Cubic.c1 : K28Cubic.K)) = 0
  rw [← map_intCast (algebraMap (𝓞 K28Cubic.K) K28Cubic.K) K28Cubic.c1]
  apply count_spanSingleton_algebraMap_eq_zero_of_not_dvd_absNorm v p hunder
  rw [show (K28Cubic.c1 : 𝓞 K28Cubic.K) = (K28Cubic.c1.natAbs : 𝓞 K28Cubic.K) by
    rw [Nat.cast_natAbs, abs_of_pos K28Cubic.c1_pos]]
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, K28Cubic.finrank_K]
  have hbelow : below v = p := by
    change (v.asIdeal.under ℤ).absNorm = p
    rw [hunder, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]
  have hprime : p.Prime := by
    rw [← hbelow]
    exact below_prime v
  simpa only [pow_three, hprime.dvd_mul, not_or] using And.intro hp (And.intro hp hp)

/-- Powers of distinct rational primes cannot cross-divide. -/
theorem prime_dvd_pow_eq {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : n ≠ 0) :
    p ∣ q ^ n ↔ p = q := by
  constructor
  · intro h
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
  · intro h
    rw [h]
    exact dvd_pow_self q hn

/-- Every rational prime dividing the fixed leading coefficient is one of the
seven primes used by the first non-scalar row. -/
theorem c1_prime_dvd {p : ℕ} (hp : p.Prime) (h : p ∣ K28Cubic.c1.natAbs) :
    p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  have hfactor : K28Cubic.c1.natAbs = 2^10 * 5^3 * 7^2 * 11^1 * 13^2 * 17^2 * 19^1 := by
    decide
  rw [hfactor] at h
  simpa only [hp.dvd_mul,
    prime_dvd_pow_eq hp (q := 2) (n := 10) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 5) (n := 3) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 7) (n := 2) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 11) (n := 1) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 13) (n := 2) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 17) (n := 2) (by norm_num) (by decide),
    prime_dvd_pow_eq hp (q := 19) (n := 1) (by norm_num) (by decide), or_assoc] using h

/-- True transport to the nine-bad-rational-prime localized fibre. -/
theorem primeCharacter_eq_zero_of_smallRationalPrime (χ : Character)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ) (hp : p.Prime)
    (hv : below v = p)
    (h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨
      p = 19 ∨ p = 48463) :
    primeCharacter χ v = 0 := by
  apply primeCharacter_eq_zero_of_smallPlace χ v
  rw [← smallBadPlaces_eq_smallPlaces]
  letI : Fact p.Prime := ⟨hp⟩
  have hover : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨?_⟩
    rw [← hv]
    exact (under_eq_span_below v).symm
  apply transported_mem_smallBadPlaces p hp v hover
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [smallRationalPrimes, natGenerator_rationalPlace]

/-- In particular every `c1` factor cancels through the real localized character. -/
theorem primeCharacter_eq_zero_of_c1_dvd (χ : Character) (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (hv : below v = p)
    (h : p ∣ K28Cubic.c1.natAbs) : primeCharacter χ v = 0 := by
  apply primeCharacter_eq_zero_of_smallRationalPrime χ v p hp hv
  rcases c1_prime_dvd hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The rational prime stored by a datum is its actual below prime. -/
theorem below_datum (d : Datum) : below d.primeIdeal = d.rationalPrime := by
  change (d.primeIdeal.asIdeal.under ℤ).absNorm = d.rationalPrime
  rw [← d.primeIdeal_mem.2.over, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]

/-- Uniqueness of a linear-factor prime above `p`, with both membership hypotheses
referring to the same actual integral scaled element. -/
theorem eq_datum_of_scaledRaw_mem (a b : ℤ)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ) (hp : p.Prime)
    (hv : below v = p) (hm : Elkies28.K28RowSixteen.scaledRaw a b ∈ v.asIdeal)
    (d : Datum) (hpd : p = d.rationalPrime) (hb : ¬(p : ℤ) ∣ b)
    (hmem : Elkies28.K28RowSixteen.scaledRaw a b ∈ d.primeIdeal.asIdeal) :
    v = d.primeIdeal := by
  letI : Fact p.Prime := ⟨hp⟩
  have hexp : ¬p ∣ NumberField.RingOfIntegers.exponent theta := by
    letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
    exact hpd ▸ d.exponent
  obtain ⟨_, hunique⟩ := norm_and_unique_of_linear_mem p hexp v hv
    (a * K28Cubic.c1 - b * K28Cubic.k) b hb
    (show ((a * K28Cubic.c1 - b * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K) -
      (b : 𝓞 K28Cubic.K) * theta ∈ v.asIdeal by exact hm)
  exact (hunique d.primeIdeal (by rw [below_datum, hpd]) hmem).symm

/-- A nonzero integral scaled valuation is precisely the membership direction
needed by uniqueness. -/
theorem scaledRaw_mem_of_exponent_ne_zero (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (h : scaledRawExponents a b hab v ≠ 0) :
    Elkies28.K28RowSixteen.scaledRaw a b ∈ v.asIdeal := by
  by_contra hm
  exact h (scaledRawExponents_eq_zero_of_not_mem a b hab v hm)

/-- Datum form of the integral scaled valuation atom. -/
theorem scaledRawExponents_datum_eq_norm_factorization
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (d : Datum) (hcol : d.rawColumn < 92945)
    (hb : ¬(d.rationalPrime : ℤ) ∣ b)
    (hr : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) = 0) :
    scaledRawExponents a b hab d.primeIdeal =
      ((Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs.factorization
        d.rationalPrime : ℕ) := by
  rw [← primeOfCert_certOfDatum d hcol]
  exact scaledRawExponents_primeOfCert_eq_norm_factorization a b hab
    (certOfDatum d hcol) hb hr

/-- Root and algebraic-norm data imply actual scaled membership at a datum. -/
theorem scaledRaw_mem_datum_of_norm_dvd
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (d : Datum) (hcol : d.rawColumn < 92945)
    (hb : ¬(d.rationalPrime : ℤ) ∣ b)
    (hr : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) = 0)
    (hdvd : d.rationalPrime ∣
      (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs) :
    Elkies28.K28RowSixteen.scaledRaw a b ∈ d.primeIdeal.asIdeal := by
  have hx : Elkies28.K28RowSixteen.scaledRaw a b ≠ 0 :=
    Elkies28.K28RawKummer.scaledRaw_ne_zero hab
  have hnorm : (Algebra.norm ℤ
      (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx)
  apply scaledRaw_mem_of_exponent_ne_zero a b hab
  rw [scaledRawExponents_datum_eq_norm_factorization a b hab d hcol hb hr]
  exact_mod_cast (d.prime.factorization_pos_of_dvd hnorm hdvd).ne'

/-- Outside-cancellation from an explicit rational-prime cover.  The cover may
put a norm factor either in `c1` or at an actual selected datum.  Selected ideals
are identified by `hselected`, never by raw labels. -/
theorem outside_cancellation_of_prime_cover {ι : Type*}
    (χ : Character) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (N : ℕ)
    (habsNorm : (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm = N)
    (datum : ι → Datum) (selected : ι → HeightOneSpectrum (𝓞 K28Cubic.K))
    (hselected : ∀ i, selected i = (datum i).primeIdeal)
    (hmem : ∀ i, Elkies28.K28RowSixteen.scaledRaw a b ∈ (datum i).primeIdeal.asIdeal)
    (hb : ∀ i, ¬((datum i).rationalPrime : ℤ) ∣ b)
    (hcover : ∀ {p : ℕ}, p.Prime → p ∣ N →
      p ∣ K28Cubic.c1.natAbs ∨ ∃ i, p = (datum i).rationalPrime)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (hv : v ∉ Set.range selected) :
    ((rawPrincipalExponents a b hab v : ZMod 2) • primeCharacter χ v) = 0 := by
  let p := below v
  have hp : p.Prime := below_prime v
  have hover : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    simpa only [p] using under_eq_span_below v
  by_cases hs : p ∣ K28Cubic.c1.natAbs
  · rw [primeCharacter_eq_zero_of_c1_dvd χ p hp v rfl hs]
    simp
  have hc0 := count_c1Unit_zero_of_not_dvd v p hover hs
  have hscaled : scaledRawExponents a b hab v = 0 := by
    by_cases hn : p ∣ N
    · rcases hcover hp hn with hc | ⟨i, hi⟩
      · exact (hs hc).elim
      · by_cases hm : Elkies28.K28RowSixteen.scaledRaw a b ∈ v.asIdeal
        · exfalso
          apply hv
          refine ⟨i, (hselected i).trans ?_⟩
          exact (eq_datum_of_scaledRaw_mem a b v p hp rfl hm (datum i) hi
            (by rw [hi]; exact hb i) (hmem i)).symm
        · exact scaledRawExponents_eq_zero_of_not_mem a b hab v hm
    · exact scaledRawExponents_eq_zero_of_not_dvd_absNorm a b hab N habsNorm v p hover hn
  rw [rawPrincipalExponents_eq_scaledRawExponents_sub_count_c1Unit, hscaled, hc0]
  simp

/-- Fully arithmetic-input version: each selected scaled membership is derived
from its own raw-column bound, coefficient/root congruence, coefficient unit
condition, and algebraic-norm divisibility. -/
theorem outside_cancellation_of_norm_dvd {ι : Type*}
    (χ : Character) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (N : ℕ)
    (habsNorm : (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm = N)
    (datum : ι → Datum) (selected : ι → HeightOneSpectrum (𝓞 K28Cubic.K))
    (hselected : ∀ i, selected i = (datum i).primeIdeal)
    (hcol : ∀ i, (datum i).rawColumn < 92945)
    (hb : ∀ i, ¬((datum i).rationalPrime : ℤ) ∣ b)
    (hr : ∀ i, (a : ZMod (datum i).rationalPrime) +
      (b : ZMod (datum i).rationalPrime) * ((datum i).rawRoot : ZMod (datum i).rationalPrime) = 0)
    (hdvd : ∀ i, (datum i).rationalPrime ∣
      (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs)
    (hcover : ∀ {p : ℕ}, p.Prime → p ∣ N →
      p ∣ K28Cubic.c1.natAbs ∨ ∃ i, p = (datum i).rationalPrime)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (hv : v ∉ Set.range selected) :
    ((rawPrincipalExponents a b hab v : ZMod 2) • primeCharacter χ v) = 0 := by
  exact outside_cancellation_of_prime_cover χ a b hab N habsNorm datum selected hselected
    (fun i => scaledRaw_mem_datum_of_norm_dvd a b hab (datum i) (hcol i) (hb i) (hr i) (hdvd i))
    hb hcover v hv

/-! A small, genuine first-row audit: the 619 datum uniqueness path and a 23-adic
zero path.  These use actual integer parameters, not a surrogate norm or label. -/

private def auditA : ℤ := -14793034398038
private def auditB : ℤ := 3
private def auditN : ℕ := 2^21 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 * 19^2 *
  619^1 * 2203^1 * 7193^1 * 7283^1 * 8747^1 * 16607^1 * 25153^1 * 112663^1 *
  256181^1 * 277883^1 * 385141^1 * 570233^1
private theorem auditHab : auditA ≠ 0 ∨ auditB ≠ 0 := Or.inr (by decide : auditB ≠ 0)

private theorem audit_algebraicNorm :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw auditA auditB) = -(auditN : ℤ) := by
  change Algebra.norm ℤ (((auditA * K28Cubic.c1 - auditB * K28Cubic.k : ℤ) :
    𝓞 K28Cubic.K) - (auditB : 𝓞 K28Cubic.K) * theta) = -(auditN : ℤ)
  rw [norm_sub_mul_theta]
  norm_num [auditA, auditB, auditN, linearNorm, K28Cubic.c1, K28Cubic.k,
    K28Cubic.cubA, K28Cubic.cubC]

private theorem audit_absNorm :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw auditA auditB}).absNorm = auditN := by
  rw [Ideal.absNorm_span_singleton, audit_algebraicNorm]
  simp

/-- Actual scaled membership at the first retained first-row datum. -/
theorem audit_firstRowDatum106_mem :
    Elkies28.K28RowSixteen.scaledRaw auditA auditB ∈
      Elkies28.K28R000.datum106.primeIdeal.asIdeal := by
  apply scaledRaw_mem_datum_of_norm_dvd auditA auditB auditHab Elkies28.K28R000.datum106
    (by norm_num [Elkies28.K28R000.datum106])
    (by norm_num [auditB, Elkies28.K28R000.datum106])
    (by norm_num [auditA, auditB, Elkies28.K28R000.datum106] <;> decide +kernel)
  change 619 ∣ (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw auditA auditB)).natAbs
  rw [audit_algebraicNorm]
  norm_num [auditN]

/-- Any actual 619-over prime containing the scaled first-row element is the
selected datum prime. -/
theorem audit_firstRowDatum106_unique (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : below v = 619)
    (hm : Elkies28.K28RowSixteen.scaledRaw auditA auditB ∈ v.asIdeal) :
    v = Elkies28.K28R000.datum106.primeIdeal := by
  exact eq_datum_of_scaledRaw_mem auditA auditB v 619 (by norm_num) hv hm
    Elkies28.K28R000.datum106 (by norm_num [Elkies28.K28R000.datum106])
    (by norm_num [auditB]) audit_firstRowDatum106_mem

/-- At 23 the genuine absolute ideal norm and the `c1` ideal norm both make the
raw principal component vanish, without any selected-family assumption. -/
theorem audit_rawCharacter_zero_at_23 (χ : Character)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (hv : below v = 23) :
    ((rawPrincipalExponents auditA auditB auditHab v : ZMod 2) • primeCharacter χ v) = 0 := by
  have hunder : v.asIdeal.under ℤ = Ideal.span {(23 : ℤ)} := by
    calc
      _ = Ideal.span {(below v : ℤ)} := under_eq_span_below v
      _ = Ideal.span {(23 : ℤ)} := by norm_num [hv]
  have hs := scaledRawExponents_eq_zero_of_not_dvd_absNorm auditA auditB auditHab auditN
    audit_absNorm v 23 hunder (by norm_num [auditN])
  have hc := count_c1Unit_zero_of_not_dvd v 23 hunder (by norm_num [K28Cubic.c1])
  rw [rawPrincipalExponents_eq_scaledRawExponents_sub_count_c1Unit, hs, hc]
  simp

#print sig scaledRawExponents_eq_zero_of_not_dvd_absNorm
#print sig count_c1Unit_zero_of_not_dvd
#print sig primeCharacter_eq_zero_of_c1_dvd
#print sig eq_datum_of_scaledRaw_mem
#print sig scaledRaw_mem_datum_of_norm_dvd
#print sig outside_cancellation_of_prime_cover
#print sig outside_cancellation_of_norm_dvd
#print sig audit_firstRowDatum106_unique
#print sig audit_rawCharacter_zero_at_23

assert_axioms_only under_eq_span_below
assert_axioms_only scaledRawExponents_eq_zero_of_not_mem
assert_axioms_only scaledRawExponents_eq_zero_of_not_dvd_absNorm
assert_axioms_only count_c1Unit_zero_of_not_dvd
assert_axioms_only c1_prime_dvd
assert_axioms_only primeCharacter_eq_zero_of_smallRationalPrime
assert_axioms_only primeCharacter_eq_zero_of_c1_dvd
assert_axioms_only below_datum
assert_axioms_only eq_datum_of_scaledRaw_mem
assert_axioms_only scaledRaw_mem_of_exponent_ne_zero
assert_axioms_only scaledRawExponents_datum_eq_norm_factorization
assert_axioms_only scaledRaw_mem_datum_of_norm_dvd
assert_axioms_only outside_cancellation_of_prime_cover
assert_axioms_only outside_cancellation_of_norm_dvd
assert_axioms_only audit_firstRowDatum106_mem
assert_axioms_only audit_firstRowDatum106_unique
assert_axioms_only audit_rawCharacter_zero_at_23

end
end Elkies28.K28NonScalarOutsideCertificate

#print sig Elkies28.K28NonScalarOutsideCertificate.outside_cancellation_of_prime_cover
#print sig Elkies28.K28NonScalarOutsideCertificate.outside_cancellation_of_norm_dvd
#print axioms Elkies28.K28NonScalarOutsideCertificate.outside_cancellation_of_prime_cover
#print axioms Elkies28.K28NonScalarOutsideCertificate.outside_cancellation_of_norm_dvd
