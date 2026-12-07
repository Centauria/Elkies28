import P17Prime
import K28OddUnitSquare
import K28PrimeFromLinearFactor

open scoped nonZeroDivisors
open Polynomial NumberField

namespace SeventeenCertificate.HenselBridge

/-- Evaluation at congruent points preserves nonmembership in an ideal. -/
theorem eval_notMem_of_sub_mem_of_eval_notMem
    {S : Type*} [CommRing S] (P : Ideal S)
    (g : S[X]) {r θ : S}
    (hθr : θ - r ∈ P) (hr : g.eval r ∉ P) :
    g.eval θ ∉ P := by
  intro hθ
  apply hr
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub θ r g
  have hd : g.eval θ - g.eval r ∈ P := by
    rw [hc]
    exact P.mul_mem_right c hθr
  have := P.sub_mem hθ hd
  simpa only [sub_sub_cancel] using this

/-- A simple-root Taylor cofactor is a unit at the selected prime. -/
theorem eval_divByMonic_X_sub_C_notMem
    {S : Type*} [CommRing S] (P : Ideal S)
    (f : S[X]) (r θ : S)
    (hθr : θ - r ∈ P)
    (hderiv : f.derivative.eval θ ∉ P) :
    (f /ₘ (X - C r)).eval θ ∉ P := by
  intro hq
  apply hderiv
  have hid := congrArg (Polynomial.eval θ)
    (Polynomial.divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative f r)
  rw [← hid]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  exact P.add_mem hq (P.mul_mem_right _ hθr)

/-- If a root is simple at `P`, divisibility of `f(r)` by `P^n` lifts to
membership of `θ-r` in `P^n`.  No completion or maximality of an order is used. -/
theorem sub_mem_pow_of_prime_pow_dvd_eval
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    (v : IsDedekindDomain.HeightOneSpectrum S)
    (f : S[X]) (r θ : S) (n : ℕ)
    (hroot : f.eval θ = 0)
    (hθr : θ - r ∈ v.asIdeal)
    (hderiv : f.derivative.eval r ∉ v.asIdeal)
    (hpow : v.asIdeal ^ n ∣ Ideal.span {f.eval r}) :
    θ - r ∈ v.asIdeal ^ n := by
  let q := f /ₘ (X - C r)
  have hderivθ : f.derivative.eval θ ∉ v.asIdeal :=
    eval_notMem_of_sub_mem_of_eval_notMem v.asIdeal f.derivative hθr hderiv
  have hq : q.eval θ ∉ v.asIdeal :=
    eval_divByMonic_X_sub_C_notMem v.asIdeal f r θ hθr hderivθ
  have hfactor : (θ - r) * q.eval θ = -f.eval r := by
    have hid := congrArg (Polynomial.eval θ)
      (Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic f r)
    simpa [q, hroot] using hid
  have hprod : v.asIdeal ^ n ∣
      Ideal.span {θ - r} * Ideal.span {q.eval θ} := by
    rw [Ideal.span_singleton_mul_span_singleton, hfactor]
    simpa using hpow
  have hdvd : v.asIdeal ^ n ∣ Ideal.span {θ - r} :=
    v.prime.pow_dvd_of_dvd_mul_right n
      (by simpa only [Ideal.dvd_span_singleton] using hq) hprod
  exact Ideal.dvd_span_singleton.mp hdvd

/-- At ramification index one, integer `p^n`-divisibility gives divisibility by
`P^n` after mapping a principal ideal to the overring. -/
theorem prime_pow_dvd_span_of_int_pow_dvd
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Module.IsTorsionFree ℤ S]
    (v : IsDedekindDomain.HeightOneSpectrum S)
    (p : ℕ) [Fact p.Prime] (a : ℤ) (n : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hdvd : (p : ℤ) ^ n ∣ a) :
    v.asIdeal ^ n ∣ Ideal.span {algebraMap ℤ S a} := by
  have hpbot : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simp [NeZero.ne p]
  have hle := Ideal.le_pow_ramificationIdx'
    (p := Ideal.span {(p : ℤ)}) (P := v.asIdeal)
  have he : (Ideal.span {(p : ℤ)} : Ideal ℤ).ramificationIdx' v.asIdeal = 1 :=
    (Ideal.ramificationIdx'_eq_ramificationIdx
      (Ideal.span {(p : ℤ)}) v.asIdeal hpbot).trans hram
  rw [he, pow_one] at hle
  have hP : v.asIdeal ∣ Ideal.map (algebraMap ℤ S) (Ideal.span {(p : ℤ)}) :=
    Ideal.dvd_iff_le.mpr hle
  have hPn := pow_dvd_pow_of_dvd hP n
  apply hPn.trans
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, ← map_pow]
  exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
    (map_dvd (algebraMap ℤ S) hdvd)

/-- Integer simple-root Hensel divisibility at an unramified prime, expressed
entirely in the target Dedekind domain. -/
theorem sub_mem_pow_of_int_pow_dvd_eval
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Module.IsTorsionFree ℤ S]
    (v : IsDedekindDomain.HeightOneSpectrum S)
    (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (r : ℤ) (θ : S) (n : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hroot : aeval θ f = 0)
    (hθr : θ - algebraMap ℤ S r ∈ v.asIdeal)
    (hderiv : aeval (algebraMap ℤ S r) f.derivative ∉ v.asIdeal)
    (hdvd : (p : ℤ) ^ n ∣ f.eval r) :
    θ - algebraMap ℤ S r ∈ v.asIdeal ^ n := by
  apply sub_mem_pow_of_prime_pow_dvd_eval v
    (f.map (algebraMap ℤ S)) (algebraMap ℤ S r) θ n
  · simpa [aeval_def, Polynomial.eval_map] using hroot
  · exact hθr
  · simpa [aeval_def, Polynomial.eval_map] using hderiv
  · simpa only [Polynomial.eval_map_apply] using
      (prime_pow_dvd_span_of_int_pow_dvd v p (f.eval r) n hram hdvd)

/-- Hensel-lift form: only the selected modular root `r₀`, congruence
`r ≡ r₀ (mod p)`, and the higher residue divisibility are needed. -/
theorem sub_mem_pow_of_int_pow_dvd_eval_of_sub_dvd
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Module.IsTorsionFree ℤ S]
    (v : IsDedekindDomain.HeightOneSpectrum S)
    (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (r r₀ : ℤ) (θ : S) (n : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hroot : aeval θ f = 0)
    (hθr₀ : θ - algebraMap ℤ S r₀ ∈ v.asIdeal)
    (hderiv : aeval (algebraMap ℤ S r) f.derivative ∉ v.asIdeal)
    (hsub : (p : ℤ) ∣ r - r₀)
    (hdvd : (p : ℤ) ^ n ∣ f.eval r) :
    θ - algebraMap ℤ S r ∈ v.asIdeal ^ n := by
  apply sub_mem_pow_of_int_pow_dvd_eval v p f r θ n hram hroot _ hderiv hdvd
  have hp : algebraMap ℤ S (p : ℤ) ∈ v.asIdeal :=
    (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have hr : algebraMap ℤ S r - algebraMap ℤ S r₀ ∈ v.asIdeal := by
    obtain ⟨c, hc⟩ := hsub
    rw [← map_sub, hc, map_mul]
    exact v.asIdeal.mul_mem_right _ hp
  have ht := v.asIdeal.sub_mem hθr₀ hr
  convert ht using 1; ring

/-- Direct K28 specialization: numerical Hensel-lift rows give genuine prime-power
membership in the ring of integers, with no `dimW` or character hypothesis. -/
theorem k28_theta_sub_mem_pow_of_int_pow_dvd
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K28Cubic.K))
    (p : ℕ) [Fact p.Prime] (r r₀ : ℤ) (n : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hθr₀ : Elkies28.K28PrimeThree.theta - algebraMap ℤ _ r₀ ∈ v.asIdeal)
    (hderiv : aeval (algebraMap ℤ _ r) K28Cubic.h.derivative ∉ v.asIdeal)
    (hsub : (p : ℤ) ∣ r - r₀)
    (hdvd : (p : ℤ) ^ n ∣ K28Cubic.h.eval r) :
    Elkies28.K28PrimeThree.theta - algebraMap ℤ _ r ∈ v.asIdeal ^ n := by
  apply sub_mem_pow_of_int_pow_dvd_eval_of_sub_dvd
    v p K28Cubic.h r r₀ Elkies28.K28PrimeThree.theta n
    hram _ hθr₀ hderiv hsub hdvd
  rw [← Elkies28.K28PrimeThree.minpoly_theta]
  exact minpoly.aeval ℤ Elkies28.K28PrimeThree.theta

/-- The height-one prime of `ℤ` generated by a rational prime. -/
def intPrimeSpectrum (p : ℕ) [Fact p.Prime] :
    IsDedekindDomain.HeightOneSpectrum ℤ :=
  ⟨Ideal.span {(p : ℤ)},
    (Ideal.span_singleton_prime (Int.ofNat_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)),
    by simp [NeZero.ne p]⟩

@[simp] theorem intPrimeSpectrum_asIdeal (p : ℕ) [Fact p.Prime] :
    (intPrimeSpectrum p).asIdeal = Ideal.span {(p : ℤ)} := rfl

/-- Unramified prime powers contract to the corresponding rational-prime power. -/
theorem int_pow_dvd_of_map_mem_pow
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Module.IsTorsionFree ℤ S]
    (v : IsDedekindDomain.HeightOneSpectrum S)
    (p : ℕ) [Fact p.Prime] (a : ℤ) (n : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (ha : algebraMap ℤ S a ∈ v.asIdeal ^ n) :
    (p : ℤ) ^ n ∣ a := by
  let vp := intPrimeSpectrum p
  have : v.asIdeal.LiesOver vp.asIdeal := by
    dsimp [vp]
    infer_instance
  have hval : v.intValuation (algebraMap ℤ S a) ≤ WithZero.exp (-(n : ℤ)) :=
    (v.intValuation_le_pow_iff_mem _ n).mpr ha
  have hlies := IsDedekindDomain.HeightOneSpectrum.intValuation_liesOver vp v a
  rw [hram, pow_one] at hlies
  have hval0 : vp.intValuation a ≤ WithZero.exp (-(n : ℤ)) := by
    rwa [hlies]
  have ha0 : a ∈ vp.asIdeal ^ n := (vp.intValuation_le_pow_iff_mem a n).mp hval0
  change a ∈ (Ideal.span {(p : ℤ)}) ^ n at ha0
  rw [Ideal.span_singleton_pow] at ha0
  exact Ideal.mem_span_singleton.mp ha0

/-- Exact integer valuation below the Hensel depth also rules out a zero linear
element; no separate irrationality or sign argument is needed. -/
theorem linear_ne_zero_of_not_int_pow_dvd_succ
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Module.IsTorsionFree ℤ S]
    (v : IsDedekindDomain.HeightOneSpectrum S)
    (p : ℕ) [Fact p.Prime] (θ : S) (a b r : ℤ) (n N : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hθr : θ - algebraMap ℤ S r ∈ v.asIdeal ^ N)
    (hnN : n < N)
    (hcnot : ¬(p : ℤ) ^ (n + 1) ∣ a + b * r) :
    algebraMap ℤ S a + algebraMap ℤ S b * θ ≠ 0 := by
  intro hx
  let c : ℤ := a + b * r
  let d : S := algebraMap ℤ S b * (θ - algebraMap ℤ S r)
  have hdecomp : algebraMap ℤ S a + algebraMap ℤ S b * θ =
      algebraMap ℤ S c + d := by
    dsimp [c, d]
    simp only [Int.cast_add, Int.cast_mul]
    ring
  have hdN : d ∈ v.asIdeal ^ N :=
    (v.asIdeal ^ N).mul_mem_left (algebraMap ℤ S b) hθr
  have hcN : algebraMap ℤ S c ∈ v.asIdeal ^ N := by
    have hz : algebraMap ℤ S c + d = 0 := by rwa [← hdecomp]
    have hc : algebraMap ℤ S c = -d := by
      calc
        algebraMap ℤ S c = (algebraMap ℤ S c + d) - d := by ring
        _ = -d := by rw [hz]; ring
    rw [hc]
    exact (v.asIdeal ^ N).neg_mem hdN
  have hNdiv : (p : ℤ) ^ N ∣ c := int_pow_dvd_of_map_mem_pow v p c N hram hcN
  exact hcnot ((pow_dvd_pow (p : ℤ) (Nat.succ_le_iff.mpr hnN)).trans hNdiv)

/-- Exact prime power for a linear element whose integer constant term along a
Hensel approximation has exact `p`-adic valuation below the approximation order. -/
theorem linear_mem_pow_and_not_mem_pow_succ
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Module.IsTorsionFree ℤ S]
    (v : IsDedekindDomain.HeightOneSpectrum S)
    (p : ℕ) [Fact p.Prime] (θ : S) (a b r : ℤ) (n N : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hθr : θ - algebraMap ℤ S r ∈ v.asIdeal ^ N)
    (hnN : n < N)
    (hcdiv : (p : ℤ) ^ n ∣ a + b * r)
    (hcnot : ¬(p : ℤ) ^ (n + 1) ∣ a + b * r) :
    algebraMap ℤ S a + algebraMap ℤ S b * θ ∈ v.asIdeal ^ n ∧
      algebraMap ℤ S a + algebraMap ℤ S b * θ ∉ v.asIdeal ^ (n + 1) := by
  let c : ℤ := a + b * r
  let d : S := algebraMap ℤ S b * (θ - algebraMap ℤ S r)
  have hdecomp : algebraMap ℤ S a + algebraMap ℤ S b * θ =
      algebraMap ℤ S c + d := by
    dsimp [c, d]
    simp only [Int.cast_add, Int.cast_mul]
    ring
  have hdN : d ∈ v.asIdeal ^ N :=
    (v.asIdeal ^ N).mul_mem_left (algebraMap ℤ S b) hθr
  have hcmem : algebraMap ℤ S c ∈ v.asIdeal ^ n :=
    Ideal.dvd_span_singleton.mp
      (prime_pow_dvd_span_of_int_pow_dvd v p c n hram hcdiv)
  have hmem : algebraMap ℤ S a + algebraMap ℤ S b * θ ∈ v.asIdeal ^ n := by
    rw [hdecomp]
    exact (v.asIdeal ^ n).add_mem hcmem
      (Ideal.pow_le_pow_right hnN.le hdN)
  refine ⟨hmem, ?_⟩
  intro hx
  have hdSucc : d ∈ v.asIdeal ^ (n + 1) :=
    Ideal.pow_le_pow_right (Nat.succ_le_iff.mpr hnN) hdN
  have hcSucc : algebraMap ℤ S c ∈ v.asIdeal ^ (n + 1) := by
    have hsub := (v.asIdeal ^ (n + 1)).sub_mem hx hdSucc
    rw [hdecomp] at hsub
    simpa only [add_sub_cancel_right] using hsub
  exact hcnot (int_pow_dvd_of_map_mem_pow v p c (n + 1) hram hcSucc)

/-- Generator-facing exact-power theorem: one Hensel row of depth `N` and the
exact integer valuation of `a+b*r` determine the exact power for `a+b*theta`. -/
theorem k28_linear_mem_pow_and_not_mem_pow_succ_of_int_pow_dvd
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K28Cubic.K))
    (p : ℕ) [Fact p.Prime] (a b r r₀ : ℤ) (n N : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hθr₀ : Elkies28.K28PrimeThree.theta - algebraMap ℤ _ r₀ ∈ v.asIdeal)
    (hderiv : aeval (algebraMap ℤ _ r) K28Cubic.h.derivative ∉ v.asIdeal)
    (hsub : (p : ℤ) ∣ r - r₀)
    (hdvdN : (p : ℤ) ^ N ∣ K28Cubic.h.eval r)
    (hnN : n < N)
    (hcdiv : (p : ℤ) ^ n ∣ a + b * r)
    (hcnot : ¬(p : ℤ) ^ (n + 1) ∣ a + b * r) :
    algebraMap ℤ _ a + algebraMap ℤ _ b * Elkies28.K28PrimeThree.theta ∈
        v.asIdeal ^ n ∧
      algebraMap ℤ _ a + algebraMap ℤ _ b * Elkies28.K28PrimeThree.theta ∉
        v.asIdeal ^ (n + 1) := by
  apply linear_mem_pow_and_not_mem_pow_succ
    v p Elkies28.K28PrimeThree.theta a b r n N hram _ hnN hcdiv hcnot
  exact k28_theta_sub_mem_pow_of_int_pow_dvd
    v p r r₀ N hram hθr₀ hderiv hsub hdvdN

/-- Exact valuation immediately gives the fractional-ideal count used by the
ordinary-prime parity interface. -/
theorem k28_count_spanSingleton_linear_eq_natCast_of_int_pow_dvd
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K28Cubic.K))
    (p : ℕ) [Fact p.Prime] (a b r r₀ : ℤ) (n N : ℕ)
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (hθr₀ : Elkies28.K28PrimeThree.theta - algebraMap ℤ _ r₀ ∈ v.asIdeal)
    (hderiv : aeval (algebraMap ℤ _ r) K28Cubic.h.derivative ∉ v.asIdeal)
    (hsub : (p : ℤ) ∣ r - r₀)
    (hdvdN : (p : ℤ) ^ N ∣ K28Cubic.h.eval r)
    (hnN : n < N)
    (hcdiv : (p : ℤ) ^ n ∣ a + b * r)
    (hcnot : ¬(p : ℤ) ^ (n + 1) ∣ a + b * r) :
    FractionalIdeal.count K28Cubic.K v
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
        (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
          (algebraMap ℤ _ a + algebraMap ℤ _ b *
            Elkies28.K28PrimeThree.theta))) = (n : ℤ) := by
  have hθrN := k28_theta_sub_mem_pow_of_int_pow_dvd
    v p r r₀ N hram hθr₀ hderiv hsub hdvdN
  have hx := linear_ne_zero_of_not_int_pow_dvd_succ
    v p Elkies28.K28PrimeThree.theta a b r n N hram hθrN hnN hcnot
  obtain ⟨hmem, hnot⟩ := linear_mem_pow_and_not_mem_pow_succ
    v p Elkies28.K28PrimeThree.theta a b r n N hram hθrN hnN hcdiv hcnot
  exact Elkies28.ParityCertificate.count_spanSingleton_algebraMap_eq_natCast_of_mem_pow_not_mem_pow_succ
    v hx hmem hnot

section LocalSquare

open New WithZero

variable {K : Type} [Field K] [NumberField K]

/-- Prime-power membership bounds the completed valuation of an algebraic integer. -/
theorem valued_algebraMap_sub_one_le_exp_neg_of_mem_pow
    (v : FinPlace K) (x : 𝓞 K) (n : ℕ)
    (hx : x - 1 ∈ v.asIdeal ^ n) :
    Valued.v (algebraMap K (LocField v) (algebraMap (𝓞 K) K x) - 1) ≤
      exp (-(n : ℤ)) := by
  have heq : algebraMap K (LocField v) (algebraMap (𝓞 K) K x) - 1 =
      algebraMap K (LocField v) (algebraMap (𝓞 K) K (x - 1)) := by simp
  rw [heq, v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
  exact (v.intValuation_le_pow_iff_mem (x - 1) n).mpr hx

/-- At an odd place, positive prime-power membership gives the strict bound
used by the completed Hensel square criterion. -/
theorem valued_algebraMap_sub_one_lt_one_of_mem_pow
    (v : FinPlace K) (x : 𝓞 K) (n : ℕ) (hn : 1 ≤ n)
    (hx : x - 1 ∈ v.asIdeal ^ n) :
    Valued.v (algebraMap K (LocField v) (algebraMap (𝓞 K) K x) - 1) < 1 := by
  refine (valued_algebraMap_sub_one_le_exp_neg_of_mem_pow v x n hx).trans_lt ?_
  rw [← exp_zero, exp_lt_exp]
  omega

/-- General threshold form of the completed Hensel square criterion. -/
theorem isSquare_algebraMap_of_mem_pow_of_exp_le
    (v : FinPlace K) (x : 𝓞 K) (n : ℕ)
    (hx : x - 1 ∈ v.asIdeal ^ n)
    (hn : exp (-(n : ℤ)) ≤ Valued.v (4 : LocField v) * exp (-1 : ℤ)) :
    IsSquare (algebraMap K (LocField v) (algebraMap (𝓞 K) K x)) :=
  New.isSquare_of_v_sub_one_le
    ((valued_algebraMap_sub_one_le_exp_neg_of_mem_pow v x n hx).trans hn)

/-- At an odd place, membership in any positive power gives a local square. -/
theorem isSquare_algebraMap_of_mem_pow_of_odd
    (v : FinPlace K) (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (x : 𝓞 K) (n : ℕ) (hn : 1 ≤ n) (hx : x - 1 ∈ v.asIdeal ^ n) :
    IsSquare (algebraMap K (LocField v) (algebraMap (𝓞 K) K x)) :=
  New.isSquare_of_v_sub_one_lt_one h2
    (valued_algebraMap_sub_one_lt_one_of_mem_pow v x n hn hx)

end LocalSquare

#print axioms SeventeenCertificate.HenselBridge.valued_algebraMap_sub_one_le_exp_neg_of_mem_pow
#print axioms SeventeenCertificate.HenselBridge.valued_algebraMap_sub_one_lt_one_of_mem_pow
#print axioms SeventeenCertificate.HenselBridge.isSquare_algebraMap_of_mem_pow_of_exp_le
#print axioms SeventeenCertificate.HenselBridge.isSquare_algebraMap_of_mem_pow_of_odd

#print axioms SeventeenCertificate.HenselBridge.int_pow_dvd_of_map_mem_pow
#print axioms SeventeenCertificate.HenselBridge.linear_ne_zero_of_not_int_pow_dvd_succ
#print axioms SeventeenCertificate.HenselBridge.linear_mem_pow_and_not_mem_pow_succ
#print axioms SeventeenCertificate.HenselBridge.k28_linear_mem_pow_and_not_mem_pow_succ_of_int_pow_dvd
#print axioms SeventeenCertificate.HenselBridge.k28_count_spanSingleton_linear_eq_natCast_of_int_pow_dvd

#print axioms SeventeenCertificate.HenselBridge.sub_mem_pow_of_prime_pow_dvd_eval
#print axioms SeventeenCertificate.HenselBridge.sub_mem_pow_of_int_pow_dvd_eval_of_sub_dvd
#print axioms SeventeenCertificate.HenselBridge.k28_theta_sub_mem_pow_of_int_pow_dvd

end SeventeenCertificate.HenselBridge
