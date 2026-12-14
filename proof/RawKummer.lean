import RawLocal
import RawRootAll
import K28CompactRoot

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RawKummer

open Elkies28.K28PrimeThree Elkies28.K28CompactRoot
open Elkies28.K28CompactRoot.RawRoot
open Elkies28.K28RawPrincipalRelations
open Elkies28.K28RawLocal

/-- Distinct normalized factors are coprime to a chosen linear factor. -/
theorem isCoprime_linear_of_mem_normalizedFactors_ne
    {p : ℕ} [Fact p.Prime] {A F : (ZMod p)[X]} (t : ZMod p)
    (hL : X - C t ∈ (normalizedFactors A).toFinset)
    (hF : F ∈ (normalizedFactors A).toFinset)
    (hne : F ≠ X - C t) : IsCoprime (X - C t) F := by
  apply (irreducible_X_sub_C t).coprime_iff_not_dvd.mpr
  intro hd
  have hL' : X - C t ∈ normalizedFactors A := Multiset.mem_toFinset.mp hL
  have hF' : F ∈ normalizedFactors A := Multiset.mem_toFinset.mp hF
  exact hne (normalizedFactors_eq_of_dvd A _ hL' _ hF' hd).symm

/-- A congruence against a checked raw root excludes every other prime
over the same rational prime from the scaled raw principal ideal. -/
theorem not_dvd_scaledRaw_of_ne_primeOfCert
    (a b : ℤ) (cert : RootCert)
    (hb : ¬ (cert.p : ℤ) ∣ b)
    (hr : (a : ZMod cert.p) + (b : ZMod cert.p) * cert.r = 0)
    (Q : Ideal (𝓞 K28Cubic.K)) (hQmax : Q.IsMaximal)
    (hQunder : Q.under ℤ = Ideal.span {(cert.p : ℤ)})
    (hQne : Q ≠ (primeOfCert cert).asIdeal)
    (hdiv : Q ∣ Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}) : False := by
  letI : Fact cert.p.Prime := ⟨cert.hp⟩
  let t : ℤ := (cert.t.val : ℤ)
  have ht : ((t : ℤ) : ZMod cert.p) = cert.t := by
    simp [t, ZMod.intCast_zmod_cast]
  have hzero : ((a * K28Cubic.c1 - b * K28Cubic.k - b * t : ℤ) : ZMod cert.p) = 0 := by
    push_cast
    rw [ht]
    calc
      _ = (K28Cubic.c1 : ZMod cert.p) *
          ((a : ZMod cert.p) + (b : ZMod cert.p) * cert.r) := by
        rw [← cert.hrt]
        ring
      _ = 0 := by rw [hr, mul_zero]
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have hxeq : Elkies28.K28RowSixteen.scaledRaw a b =
      (n : 𝓞 K28Cubic.K) * (cert.p : 𝓞 K28Cubic.K) -
        (b : 𝓞 K28Cubic.K) * (theta - (t : 𝓞 K28Cubic.K)) := by
    calc
      Elkies28.K28RowSixteen.scaledRaw a b =
          ((a * K28Cubic.c1 - b * K28Cubic.k - b * t : ℤ) : 𝓞 K28Cubic.K) -
            (b : 𝓞 K28Cubic.K) * (theta - (t : 𝓞 K28Cubic.K)) := by
        simp only [Elkies28.K28RowSixteen.scaledRaw]
        push_cast
        ring
      _ = (n : 𝓞 K28Cubic.K) * (cert.p : 𝓞 K28Cubic.K) -
            (b : 𝓞 K28Cubic.K) * (theta - (t : 𝓞 K28Cubic.K)) := by
        rw [hn]
        push_cast
        ring
  have hQmem : Q ∈ (Ideal.span {(cert.p : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨hQmax.isPrime, ⟨hQunder.symm⟩⟩
  let Qp : (Ideal.span {(cert.p : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨Q, hQmem⟩
  let E := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod cert.hpExp
  have hFne : (E Qp : (ZMod cert.p)[X]) ≠ X - C cert.t := by
    intro hF
    have hqeq : Qp = primeOverOfRoot cert.p cert.t cert.hpExp cert.ht := by
      apply E.injective
      apply Subtype.ext
      simpa [E, primeOverOfRoot] using hF
    apply hQne
    exact congrArg Subtype.val hqeq
  have hFmem : (E Qp : (ZMod cert.p)[X]) ∈
      (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod cert.p)))).toFinset := by
    exact (E Qp).property
  have hLmem : X - C cert.t ∈
      (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod cert.p)))).toFinset := by
    exact linear_mem_monicFactorsMod cert.p cert.t cert.ht
  have hcop : IsCoprime (X - C cert.t) (E Qp : (ZMod cert.p)[X]) := by
    exact isCoprime_linear_of_mem_normalizedFactors_ne cert.t hLmem hFmem hFne
  obtain ⟨S, hS⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod cert.p))
    (ZMod.ringHom_surjective _) (E Qp : (ZMod cert.p)[X])
  have hmem : S.map (Int.castRingHom (ZMod cert.p)) ∈
      RingOfIntegers.monicFactorsMod theta cert.p := by
    rw [hS]
    exact (E Qp).property
  have hQspan : Q = Ideal.span {(cert.p : 𝓞 K28Cubic.K), aeval theta S} := by
    have hs := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
      cert.hpExp hmem
    have he : (⟨S.map (Int.castRingHom (ZMod cert.p)), hmem⟩ :
        RingOfIntegers.monicFactorsMod theta cert.p) = E Qp := by
      apply Subtype.ext
      exact hS
    rw [he, E.symm_apply_apply] at hs
    exact hs
  have hSmem : aeval theta S ∈ Q := by
    rw [hQspan]
    exact Ideal.subset_span (by simp)
  have hxmem : Elkies28.K28RowSixteen.scaledRaw a b ∈ Q := by
    exact (Ideal.span_singleton_le_iff_mem Q).mp (Ideal.dvd_iff_le.mp hdiv)
  apply not_mem_of_coprime_eval Q cert.p cert.hp hQmax hQunder theta b t n hb
  · rw [← hxeq]
    exact hxmem
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr hSmem
  · rw [ht, hS]
    exact hcop

/-- The fractional-ideal count of an integral ideal is its ideal multiplicity. -/
theorem count_coeIdeal_eq_multiplicity
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (J : Ideal R) (hJ : J ≠ 0) :
    FractionalIdeal.count K v (J : FractionalIdeal R⁰ K) =
      multiplicity v.asIdeal J := by
  rw [FractionalIdeal.count_coeIdeal K v hJ]
  norm_cast
  symm
  apply multiplicity_eq_of_dvd_of_not_dvd
  · have hd : Associates.mk v.asIdeal ^ (Associates.mk v.asIdeal).count
        (Associates.mk J).factors ≤ Associates.mk J :=
      (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ)
        (Associates.irreducible_mk.mpr v.irreducible)).2 le_rfl
    have hd0 : Associates.mk (v.asIdeal ^ (Associates.mk v.asIdeal).count
        (Associates.mk J).factors) ≤ Associates.mk J := by
      simpa only [Associates.mk_pow] using hd
    exact Associates.mk_le_mk_iff_dvd.mp hd0
  · intro hd
    have hd' : Associates.mk v.asIdeal ^
        ((Associates.mk v.asIdeal).count (Associates.mk J).factors + 1) ≤
          Associates.mk J := by
      have hd0 := Associates.mk_le_mk_iff_dvd.mpr hd
      simpa only [Associates.mk_pow] using hd0
    have hle := (Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ)
      (Associates.irreducible_mk.mpr v.irreducible)).1 hd'
    exact Nat.not_succ_le_self _ hle

/-- The integrally scaled raw element is nonzero whenever its coefficient
pair is nonzero. -/
theorem scaledRaw_ne_zero {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    Elkies28.K28RowSixteen.scaledRaw a b ≠ 0 := by
  intro h
  apply rawElement_ne_zero hab
  have hs : (K28Cubic.c1 : K28Cubic.K) * rawElement a b = 0 := by
    rw [← coe_scaledRaw, h]
    simp
  exact (mul_eq_zero.mp hs).resolve_left c1_ne_zero

/-- Exact prime multiplicity for any checked generic root, including higher
order and ramified cases. -/
theorem multiplicity_scaledRaw_primeOfCert
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (cert : RootCert)
    (hb : ¬ (cert.p : ℤ) ∣ b)
    (hr : (a : ZMod cert.p) + (b : ZMod cert.p) * cert.r = 0)
    (e : ℕ) (he : cert.p ^ e ∣
      (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs)
    (he1 : ¬ cert.p ^ (e + 1) ∣
      (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs) :
    multiplicity (primeOfCert cert).asIdeal
      (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}) = e := by
  apply multiplicity_span_eq_of_norm _ (scaledRaw_ne_zero hab) (primeOfCert cert)
    cert.p e cert.hp (primeOfCert_absNorm cert)
  · intro Q hQmax hQunder hQne hdiv
    exact not_dvd_scaledRaw_of_ne_primeOfCert a b cert hb hr Q hQmax hQunder hQne hdiv
  · exact he
  · exact he1

/-- Exact scaled valuation at a checked generic root. -/
theorem scaledRawExponents_primeOfCert
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (cert : RootCert) (e : ℕ)
    (hm : multiplicity (primeOfCert cert).asIdeal
      (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}) = e) :
    scaledRawExponents a b hab (primeOfCert cert) = e := by
  have hJ : Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact scaledRaw_ne_zero hab
  rw [scaledRawExponents_apply, count_coeIdeal_eq_multiplicity _ _ hJ]
  exact_mod_cast hm

/-- The fixed raw-model scaling has zero valuation at a generic certified
prime. -/
theorem count_c1Unit_primeOfCert (cert : RootCert) :
    FractionalIdeal.count K28Cubic.K (primeOfCert cert)
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (c1Unit : K28Cubic.K)) = 0 := by
  have hc1 : ¬ (cert.p : ℤ) ∣ K28Cubic.c1 := by
    intro hd
    apply cert.hc1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  have hPU : (primeOfCert cert).asIdeal.under ℤ = Ideal.span {(cert.p : ℤ)} :=
    (primeOfCert_mem_primesOver cert).2.over.symm
  have hcnot : ¬ (primeOfCert cert).asIdeal ∣
      Ideal.span {(K28Cubic.c1 : 𝓞 K28Cubic.K)} := by
    intro hd
    apply hc1
    have hm : (K28Cubic.c1 : 𝓞 K28Cubic.K) ∈ (primeOfCert cert).asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd)
    have hm' : (K28Cubic.c1 : ℤ) ∈ Ideal.span {(cert.p : ℤ)} := by
      rw [← hPU, Ideal.mem_under]
      exact hm
    exact Ideal.mem_span_singleton.mp hm'
  change FractionalIdeal.count K28Cubic.K (primeOfCert cert)
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (K28Cubic.c1 : K28Cubic.K)) = 0
  have hspaneq : ((Ideal.span {(K28Cubic.c1 : 𝓞 K28Cubic.K)} :
      Ideal (𝓞 K28Cubic.K)) : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) =
        FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (K28Cubic.c1 : K28Cubic.K) := by
    exact FractionalIdeal.coeIdeal_span_singleton (K28Cubic.c1 : 𝓞 K28Cubic.K)
  have hcJ : Ideal.span {(K28Cubic.c1 : 𝓞 K28Cubic.K)} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast c1_ne_zero
  rw [← hspaneq, count_coeIdeal_eq_multiplicity _ _ hcJ]
  norm_cast
  exact multiplicity_eq_zero_of_not_dvd hcnot

/-- Exact raw (fractional) valuation at a checked generic root. -/
theorem rawPrincipalExponents_primeOfCert
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (cert : RootCert) (e : ℕ)
    (hm : multiplicity (primeOfCert cert).asIdeal
      (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}) = e) :
    rawPrincipalExponents a b hab (primeOfCert cert) = e := by
  have hs := scaledRawExponents_primeOfCert a b hab cert e hm
  have hc := count_c1Unit_primeOfCert cert
  have hc0 : FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (c1Unit : K28Cubic.K) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero _)
  have hr0 : FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (rawUnit a b hab : K28Cubic.K) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero _)
  have hprod : FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (scaledRawUnit a b hab : K28Cubic.K) =
        FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (c1Unit : K28Cubic.K) *
          FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (rawUnit a b hab : K28Cubic.K) := by
    rw [← map_mul]
    rfl
  have hmul := congrArg (FractionalIdeal.count K28Cubic.K (primeOfCert cert)) hprod
  rw [FractionalIdeal.count_mul K28Cubic.K _ hc0 hr0, hc, zero_add,
    spanSingleton_scaledRawUnit] at hmul
  rw [scaledRawExponents_apply] at hs
  change FractionalIdeal.count K28Cubic.K (primeOfCert cert)
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (rawUnit a b hab : K28Cubic.K)) = e
  rw [← hmul]
  exact hs

#print sig Elkies28.K28RawKummer.not_dvd_scaledRaw_of_ne_primeOfCert
#print sig Elkies28.K28RawKummer.count_coeIdeal_eq_multiplicity
#print sig Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert
#print sig Elkies28.K28RawKummer.rawPrincipalExponents_primeOfCert
#print axioms Elkies28.K28RawKummer.isCoprime_linear_of_mem_normalizedFactors_ne
#print axioms Elkies28.K28RawKummer.not_dvd_scaledRaw_of_ne_primeOfCert
#print axioms Elkies28.K28RawKummer.count_coeIdeal_eq_multiplicity
#print axioms Elkies28.K28RawKummer.scaledRaw_ne_zero
#print axioms Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert
#print axioms Elkies28.K28RawKummer.scaledRawExponents_primeOfCert
#print axioms Elkies28.K28RawKummer.count_c1Unit_primeOfCert
#print axioms Elkies28.K28RawKummer.rawPrincipalExponents_primeOfCert

end Elkies28.K28RawKummer
