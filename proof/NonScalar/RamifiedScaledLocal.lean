import NonScalar.SeparableThetaLocal

/-!
# Exact local certificates at the ramified 17- and 19-adic places

At a double root the simple-root Hensel argument is not applicable.  Instead we
use the actual two-prime fibre `p*O = P^2 U`, exclude the numerator at the simple
prime `U` by its theta residue, and read the exact multiplicity at `P` from one
prime-power divisibility of the integer norm.  This factors no whole row norm:
the only arithmetic inputs are `v_p(Norm(x))` and a unit residue at `U`.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.NonScalar.RamifiedScaledLocal

noncomputable section

open Elkies28 Elkies28.K28PrimeThree Elkies28.K28Special Elkies28.GeneralKummer
open Elkies28.IntermediatePrimes Elkies28.NonScalar.SeparableThetaLocal

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private abbrev O := 𝓞 K28Cubic.K

/-- The actual ramified and simple places above 17 and 19. -/
abbrev vSeventeenRam : HeightOneSpectrum O := K28Special.column011.prime
abbrev vSeventeenSimple : HeightOneSpectrum O := K28Special.column012.prime
abbrev vNineteenRam : HeightOneSpectrum O := K28Special.column014.prime
abbrev vNineteenSimple : HeightOneSpectrum O := K28Special.column013.prime

/-- A numerator-only certificate: the exact p-adic norm digit at the ramified
place and a nonzero linear residue at the other, simple place in the fibre. -/
structure RamifiedNormCertificate where
  e : ℕ

def RamifiedNormCertificate.ValidAt (p : ℕ) (a b simpleRoot : ℤ)
    (x : RamifiedNormCertificate) : Prop :=
  p ^ x.e ∣ (RawArithmetic.rawLinearNorm
    (a * K28Cubic.c1 - b * K28Cubic.k) b).natAbs ∧
  ¬p ^ (x.e + 1) ∣ (RawArithmetic.rawLinearNorm
    (a * K28Cubic.c1 - b * K28Cubic.k) b).natAbs ∧
  ¬(p : ℤ) ∣ thetaScaledResidue a b simpleRoot

instance (p : ℕ) (a b simpleRoot : ℤ) (x : RamifiedNormCertificate) :
    Decidable (x.ValidAt p a b simpleRoot) := by
  unfold RamifiedNormCertificate.ValidAt
  infer_instance

/-- A scaled numerator divisible by a simple theta-Kummer prime would have
integral linear residue zero modulo the underlying rational prime. -/
theorem scaledRaw_not_dvd_simple (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum O) (a b simpleRoot : ℤ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hθ : theta - algebraMap ℤ O simpleRoot ∈ v.asIdeal)
    (hres : ¬(p : ℤ) ∣ thetaScaledResidue a b simpleRoot) :
    ¬v.asIdeal ∣ Ideal.span {K28RowSixteen.scaledRaw a b} := by
  rw [Ideal.dvd_span_singleton]
  intro hm
  have hs : algebraMap ℤ O (thetaScaledResidue a b simpleRoot) ∈ v.asIdeal := by
    have hh := v.asIdeal.add_mem hm
      (Ideal.mul_mem_left v.asIdeal (algebraMap ℤ O b) hθ)
    convert hh using 1 <;>
      simp only [K28RowSixteen.scaledRaw, thetaScaledResidue, map_add, map_mul,
        map_sub, algebraMap_int_eq, eq_intCast] <;> push_cast <;> ring
  have hd := int_pow_dvd_of_map_mem_pow p v (thetaScaledResidue a b simpleRoot) 1
    hram (by simpa using hs)
  exact hres (by simpa using hd)

/-- Exact ideal multiplicity from one prime-power valuation of the norm and
exclusion of every other maximal ideal above that rational prime. -/
theorem multiplicity_span_eq_of_norm
    (x : O) (hx : x ≠ 0) (P : HeightOneSpectrum O) (p e : ℕ) (hp : p.Prime)
    (hP : P.asIdeal.absNorm = p)
    (hother : ∀ Q : Ideal O, Q.IsMaximal → Q.under ℤ = Ideal.span {(p : ℤ)} →
      Q ≠ P.asIdeal → ¬Q ∣ Ideal.span {x})
    (he : p ^ e ∣ (Algebra.norm ℤ x).natAbs)
    (he1 : ¬p ^ (e + 1) ∣ (Algebra.norm ℤ x).natAbs) :
    multiplicity P.asIdeal (Ideal.span {x}) = e := by
  let n := multiplicity P.asIdeal (Ideal.span {x})
  have hdvd : P.asIdeal ^ n ∣ Ideal.span {x} := pow_multiplicity_dvd _ _
  have hnormdvd : p ^ n ∣ (Algebra.norm ℤ x).natAbs := by
    have hd := map_dvd Ideal.absNorm hdvd
    simpa only [map_pow, hP, Ideal.absNorm_span_singleton] using hd
  have hnle : n ≤ e := by
    by_contra h
    have hen : e + 1 ≤ n := by omega
    exact he1 ((pow_dvd_pow p hen).trans hnormdvd)
  have hele : e ≤ n := by
    by_contra h
    have hne : n + 1 ≤ e := by omega
    obtain ⟨J, hJ⟩ := hdvd
    have hnormJ : (Algebra.norm ℤ x).natAbs = p ^ n * J.absNorm := by
      calc
        _ = (Ideal.span {x}).absNorm := (Ideal.absNorm_span_singleton x).symm
        _ = (P.asIdeal ^ n * J).absNorm := congrArg Ideal.absNorm hJ
        _ = p ^ n * J.absNorm := by simp only [map_mul, map_pow, hP]
    have hNsucc : p ^ (n + 1) ∣ p ^ n * J.absNorm := by
      rw [← hnormJ]
      exact (pow_dvd_pow p hne).trans he
    have hpJ : p ∣ J.absNorm := by
      rw [pow_succ] at hNsucc
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.pos) hNsucc
    obtain ⟨Q, hQmax, hQunder, hQJ⟩ :=
      Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp J hpJ
    have hQne : Q ≠ P.asIdeal := by
      intro hQP
      subst Q
      have hPsucc : P.asIdeal ^ (n + 1) ∣ Ideal.span {x} := by
        obtain ⟨Z, hZ⟩ := hQJ
        refine ⟨Z, ?_⟩
        rw [hJ, pow_succ, hZ]
        ac_rfl
      have hfin : FiniteMultiplicity P.asIdeal (Ideal.span {x}) :=
        FiniteMultiplicity.of_prime_left P.prime
          (by simpa [Ideal.span_singleton_eq_bot] using hx)
      exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self n) hPsucc
    apply hother Q hQmax hQunder hQne
    rw [hJ]
    exact dvd_mul_of_dvd_right hQJ _
  exact Nat.le_antisymm hnle hele

/-- Generic exact certificate at a degree-one ramified place whose fibre has
just one other (simple, degree-one) place.  No Hensel or derivative hypothesis
at the ramified place occurs. -/
theorem exact_of_two_prime_fibre (p : ℕ) [Fact p.Prime]
    (P U : HeightOneSpectrum O) (a b simpleRoot : ℤ)
    (cert : RamifiedNormCertificate)
    (hPabs : P.asIdeal.absNorm = p)
    (hpair : (Ideal.span {(p : ℤ)}).primesOver O = {P.asIdeal, U.asIdeal})
    [U.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hUram : U.asIdeal.ramificationIdx ℤ = 1)
    (hθU : theta - algebraMap ℤ O simpleRoot ∈ U.asIdeal)
    (valid : cert.ValidAt p a b simpleRoot) :
    K28RowSixteen.scaledRaw a b ∈ P.asIdeal ^ cert.e ∧
    K28RowSixteen.scaledRaw a b ∉ P.asIdeal ^ (cert.e + 1) := by
  rcases valid with ⟨he, he1, hres⟩
  have hnorm := RawArithmetic.norm_scaledRaw a b
  have hx : K28RowSixteen.scaledRaw a b ≠ 0 := by
    intro hx
    rw [hx, Algebra.norm_zero] at hnorm
    have hz : RawArithmetic.rawLinearNorm
        (a * K28Cubic.c1 - b * K28Cubic.k) b = 0 := hnorm.symm
    exact he1 (by simp [hz])
  have hU : ¬U.asIdeal ∣ Ideal.span {K28RowSixteen.scaledRaw a b} :=
    scaledRaw_not_dvd_simple p U a b simpleRoot hUram hθU hres
  have hother : ∀ Q : Ideal O, Q.IsMaximal →
      Q.under ℤ = Ideal.span {(p : ℤ)} → Q ≠ P.asIdeal →
      ¬Q ∣ Ideal.span {K28RowSixteen.scaledRaw a b} := by
    intro Q hQmax hQunder hQne hQdvd
    have hQmem : Q ∈ (Ideal.span {(p : ℤ)}).primesOver O :=
      ⟨hQmax.isPrime, ⟨hQunder.symm⟩⟩
    rw [hpair] at hQmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQmem
    rcases hQmem with rfl | rfl
    · exact hQne rfl
    · exact hU hQdvd
  have hmult : multiplicity P.asIdeal
      (Ideal.span {K28RowSixteen.scaledRaw a b}) = cert.e := by
    apply multiplicity_span_eq_of_norm _ hx P p cert.e Fact.out hPabs hother
    · simpa only [RawArithmetic.norm_scaledRaw] using he
    · simpa only [RawArithmetic.norm_scaledRaw] using he1
  constructor
  · apply Ideal.dvd_span_singleton.mp
    have h := pow_multiplicity_dvd P.asIdeal
      (Ideal.span {K28RowSixteen.scaledRaw a b})
    rwa [hmult] at h
  · intro hm
    have hfin : FiniteMultiplicity P.asIdeal
        (Ideal.span {K28RowSixteen.scaledRaw a b}) :=
      FiniteMultiplicity.of_prime_left P.prime
        (by simpa [Ideal.span_singleton_eq_bot] using hx)
    have hn := (hfin.multiplicity_eq_iff.mp hmult).2
    exact hn (Ideal.dvd_span_singleton.mpr hm)

/-! Actual Kummer data for the two ramified fibres. -/

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : (Ideal.span {(17 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 17
local instance : (Ideal.span {(19 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 19
local instance : vSeventeenSimple.asIdeal.LiesOver (Ideal.span {(17 : ℤ)}) :=
  K28Special.column012.mem_primesOver.2
local instance : vNineteenSimple.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}) :=
  K28Special.column013.mem_primesOver.2

lemma seventeen_ramification_two : vSeventeenRam.asIdeal.ramificationIdx ℤ = 2 := by
  change ((primeOverQ delta 17 (K28Special.Qadd 4)
    not_seventeen_dvd_exponent_delta K28Special.Seventeen.mem4).1 :
      Ideal O).ramificationIdx ℤ = 2
  have hQ : (K28Special.Qadd 4).map (Int.castRingHom (ZMod 17)) =
      X + C (4 : ZMod 17) := by simp [K28Special.Qadd, C_ofNat]
  dsimp only [primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventeen_dvd_exponent_delta K28Special.Seventeen.mem4,
    hQ, minpoly_delta,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-(4 : ZMod 17)))),
    normalizedFactors_deltaPoly_seventeen,
    (monic_X_add_C (4 : ZMod 17)).normalize_eq_self]
  simp [seventeenFactors] <;> decide

lemma nineteen_ramification_two : vNineteenRam.asIdeal.ramificationIdx ℤ = 2 := by
  change ((primeOverQ delta 19 (K28Special.Qadd 18)
    not_nineteen_dvd_exponent_delta K28Special.Nineteen.mem18).1 :
      Ideal O).ramificationIdx ℤ = 2
  have hQ : (K28Special.Qadd 18).map (Int.castRingHom (ZMod 19)) =
      X + C (18 : ZMod 19) := by simp [K28Special.Qadd, C_ofNat]
  dsimp only [primeOverQ]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_nineteen_dvd_exponent_delta K28Special.Nineteen.mem18,
    hQ, minpoly_delta,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-(18 : ZMod 19)))),
    normalizedFactors_deltaPoly_nineteen,
    (monic_X_add_C (18 : ZMod 19)).normalize_eq_self]
  have hne : (4 : ZMod 19) ≠ 18 := by decide
  simp [nineteenFactors, hne, hne.symm] <;> norm_num

lemma seventeen_ram_ne_simple : vSeventeenRam.asIdeal ≠ vSeventeenSimple.asIdeal := by
  intro h
  have he := congrArg (fun I : Ideal O => I.ramificationIdx ℤ) h
  rw [seventeen_ramification_two, SeparableThetaLocal.seventeen_ramification] at he
  omega

lemma nineteen_ram_ne_simple : vNineteenRam.asIdeal ≠ vNineteenSimple.asIdeal := by
  intro h
  have he := congrArg (fun I : Ideal O => I.ramificationIdx ℤ) h
  rw [nineteen_ramification_two, SeparableThetaLocal.nineteen_ramification] at he
  omega

lemma seventeen_primesOver_eq_pair :
    (Ideal.span {(17 : ℤ)}).primesOver O =
      {vSeventeenRam.asIdeal, vSeventeenSimple.asIdeal} := by
  have hcard : ((Ideal.span {(17 : ℤ)}).primesOver O).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact card_primesOver_seventeen
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact K28Special.column011.mem_primesOver
    · exact K28Special.column012.mem_primesOver
  · rw [hcard, Set.ncard_pair seventeen_ram_ne_simple]
  · exact IsDedekindDomain.primesOver_finite _ _

lemma nineteen_primesOver_eq_pair :
    (Ideal.span {(19 : ℤ)}).primesOver O =
      {vNineteenRam.asIdeal, vNineteenSimple.asIdeal} := by
  have hcard : ((Ideal.span {(19 : ℤ)}).primesOver O).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact card_primesOver_nineteen
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact K28Special.column014.mem_primesOver
    · exact K28Special.column013.mem_primesOver
  · rw [hcard, Set.ncard_pair nineteen_ram_ne_simple]
  · exact IsDedekindDomain.primesOver_finite _ _

lemma seventeen_ram_absNorm : vSeventeenRam.asIdeal.absNorm = 17 := by
  apply GeneralKummer.primeQ_absNorm_of_degree_one delta 17
    (K28Special.Qadd 4) not_seventeen_dvd_exponent_delta K28Special.Seventeen.mem4
  rw [K28Special.Qadd_map, natDegree_X_add_C]

lemma nineteen_ram_absNorm : vNineteenRam.asIdeal.absNorm = 19 := by
  apply GeneralKummer.primeQ_absNorm_of_degree_one delta 19
    (K28Special.Qadd 18) not_nineteen_dvd_exponent_delta K28Special.Nineteen.mem18
  rw [K28Special.Qadd_map, natDegree_X_add_C]

/-- All-pairs exact local theorem at the actual ramified 17-adic place. -/
theorem seventeen_exact (a b : ℤ) (cert : RamifiedNormCertificate)
    (valid : cert.ValidAt 17 a b 4) :
    K28RowSixteen.scaledRaw a b ∈ vSeventeenRam.asIdeal ^ cert.e ∧
    K28RowSixteen.scaledRaw a b ∉ vSeventeenRam.asIdeal ^ (cert.e + 1) := by
  letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  letI : vSeventeenSimple.asIdeal.LiesOver (Ideal.span {(17 : ℤ)}) :=
    K28Special.column012.mem_primesOver.2
  exact exact_of_two_prime_fibre 17 vSeventeenRam vSeventeenSimple a b 4 cert
    seventeen_ram_absNorm seventeen_primesOver_eq_pair
    SeparableThetaLocal.seventeen_ramification SeparableThetaLocal.seventeen_theta_root valid

/-- All-pairs exact local theorem at the actual ramified 19-adic place. -/
theorem nineteen_exact (a b : ℤ) (cert : RamifiedNormCertificate)
    (valid : cert.ValidAt 19 a b 18) :
    K28RowSixteen.scaledRaw a b ∈ vNineteenRam.asIdeal ^ cert.e ∧
    K28RowSixteen.scaledRaw a b ∉ vNineteenRam.asIdeal ^ (cert.e + 1) := by
  letI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  letI : vNineteenSimple.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}) :=
    K28Special.column013.mem_primesOver.2
  exact exact_of_two_prime_fibre 19 vNineteenRam vNineteenSimple a b 18 cert
    nineteen_ram_absNorm nineteen_primesOver_eq_pair
    SeparableThetaLocal.nineteen_ramification SeparableThetaLocal.nineteen_theta_root valid

end
end Elkies28.NonScalar.RamifiedScaledLocal
