import K28CompactRoot
import K28Special

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.PrimeDistinct

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

open Elkies28.K28PrimeThree Elkies28.K28CompactRoot
open Elkies28.K28GlobalPrime Elkies28.K28Column Elkies28.K28Special

/-- Primes lying over different rational primes are distinct. -/
theorem ne_of_primesOver_ne {p q : ℕ}
    {v w : HeightOneSpectrum (𝓞 K28Cubic.K)}
    (hp : p.Prime) (hq : q.Prime)
    (hv : v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K))
    (hw : w.asIdeal ∈ (Ideal.span {(q : ℤ)}).primesOver (𝓞 K28Cubic.K))
    (hpq : p ≠ q) : v ≠ w := by
  intro heq
  have hspan : Ideal.span {(p : ℤ)} = Ideal.span {(q : ℤ)} := by
    calc
      Ideal.span {(p : ℤ)} = v.asIdeal.under ℤ := hv.2.over
      _ = w.asIdeal.under ℤ := by rw [heq]
      _ = Ideal.span {(q : ℤ)} := hw.2.over.symm
  have hpmem : (p : ℤ) ∈ Ideal.span {(q : ℤ)} := by
    rw [← hspan]
    exact Ideal.mem_span_singleton_self _
  have hdvdZ : (q : ℤ) ∣ (p : ℤ) := Ideal.mem_span_singleton.mp hpmem
  have hdvd : q ∣ p := by exact_mod_cast hdvdZ
  have hqp : q = p := (Nat.dvd_prime hp).mp hdvd |>.resolve_left hq.ne_one
  exact hpq hqp.symm

/-- Certified ordinary primes over different rational primes are distinct. -/
theorem primeOfCert_ne_of_p_ne (c d : RootCert) (hpq : c.p ≠ d.p) :
    primeOfCert c ≠ primeOfCert d := by
  exact ne_of_primesOver_ne c.hp d.hp
    (primeOfCert_mem_primesOver c) (primeOfCert_mem_primesOver d) hpq

/-- Different translated roots over the same rational prime give different
Kummer primes, by injectivity of the prime/factor equivalence. -/
theorem primeOfRoot_ne_of_root_ne {p : ℕ} [Fact p.Prime]
    {t u : ZMod p} {hp : ¬ p ∣ RingOfIntegers.exponent theta}
    {ht : hEval p t = 0} {hu : hEval p u = 0} (htu : t ≠ u) :
    primeOfRoot p t hp ht ≠ primeOfRoot p u hp hu := by
  intro heq
  have hsub : primeOverOfRoot p t hp ht = primeOverOfRoot p u hp hu := by
    apply Subtype.ext
    exact congrArg HeightOneSpectrum.asIdeal heq
  have hf := congrArg
    (fun z => NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp z) hsub
  have hpoly : (X - C t : (ZMod p)[X]) = X - C u := by
    simpa only [primeOverOfRoot, Equiv.apply_symm_apply] using congrArg Subtype.val hf
  have heval := congrArg (Polynomial.eval 0) hpoly
  apply htu
  simpa using heval

/-- Norm of a column whose inertia degree has been computed. -/
theorem column_absNorm_of_inertia (c : Column) (f : ℕ)
    (hf : c.prime.asIdeal.inertiaDeg ℤ = f) :
    c.prime.asIdeal.absNorm = c.rationalPrime ^ f := by
  letI : c.prime.asIdeal.LiesOver (Ideal.span {(c.rationalPrime : ℤ)}) :=
    c.mem_primesOver.2
  have h := Ideal.pow_inertiaDeg c.rationalPrime c.prime.asIdeal
  rw [hf] at h
  exact h.symm

/-- The translated root-zero column above three has norm three. -/
theorem column004_absNorm : column004.prime.asIdeal.absNorm = 3 := by
  apply column_absNorm_of_inertia column004 1
  change (K28GlobalPrime.prime 3 0 _ _).asIdeal.inertiaDeg ℤ = 1
  exact K28GlobalPrime.prime_inertia 3 0 _ _

/-- The two retained degree-one columns above five used by row 16. -/
theorem column006_absNorm : column006.prime.asIdeal.absNorm = 5 := by
  apply column_absNorm_of_inertia column006 1
  change (GeneralKummer.primeQ K28PrimeFive.eta 5 (Qadd 2)
    K28PrimeFive.not_five_dvd_exponent_eta Five.mem2).asIdeal.inertiaDeg ℤ = 1
  change ((GeneralKummer.primeOverQ K28PrimeFive.eta 5 (Qadd 2)
    K28PrimeFive.not_five_dvd_exponent_eta Five.mem2).1).inertiaDeg ℤ = 1
  dsimp only [GeneralKummer.primeOverQ]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    K28PrimeFive.not_five_dvd_exponent_eta Five.mem2]
  rw [Qadd_map]
  simp

theorem column007_absNorm : column007.prime.asIdeal.absNorm = 5 := by
  apply column_absNorm_of_inertia column007 1
  change (GeneralKummer.primeQ K28PrimeFive.eta 5 (Qadd 3)
    K28PrimeFive.not_five_dvd_exponent_eta Five.mem3).asIdeal.inertiaDeg ℤ = 1
  change ((GeneralKummer.primeOverQ K28PrimeFive.eta 5 (Qadd 3)
    K28PrimeFive.not_five_dvd_exponent_eta Five.mem3).1).inertiaDeg ℤ = 1
  dsimp only [GeneralKummer.primeOverQ]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    K28PrimeFive.not_five_dvd_exponent_eta Five.mem3]
  rw [Qadd_map]
  simp

/-- The ramified degree-one columns above seventeen and nineteen. -/
theorem column011_absNorm : column011.prime.asIdeal.absNorm = 17 := by
  apply column_absNorm_of_inertia column011 1
  change (GeneralKummer.primeQ IntermediatePrimes.delta 17 (Qadd 4)
    IntermediatePrimes.not_seventeen_dvd_exponent_delta Seventeen.mem4).asIdeal.inertiaDeg ℤ = 1
  change ((GeneralKummer.primeOverQ IntermediatePrimes.delta 17 (Qadd 4)
    IntermediatePrimes.not_seventeen_dvd_exponent_delta Seventeen.mem4).1).inertiaDeg ℤ = 1
  dsimp only [GeneralKummer.primeOverQ]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    IntermediatePrimes.not_seventeen_dvd_exponent_delta Seventeen.mem4]
  rw [Qadd_map]
  simp

theorem column013_absNorm : column013.prime.asIdeal.absNorm = 19 := by
  apply column_absNorm_of_inertia column013 1
  change (GeneralKummer.primeQ IntermediatePrimes.delta 19 (Qadd 4)
    IntermediatePrimes.not_nineteen_dvd_exponent_delta Nineteen.mem4).asIdeal.inertiaDeg ℤ = 1
  change ((GeneralKummer.primeOverQ IntermediatePrimes.delta 19 (Qadd 4)
    IntermediatePrimes.not_nineteen_dvd_exponent_delta Nineteen.mem4).1).inertiaDeg ℤ = 1
  dsimp only [GeneralKummer.primeOverQ]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    IntermediatePrimes.not_nineteen_dvd_exponent_delta Nineteen.mem4]
  rw [Qadd_map]
  simp

end
end Elkies28.NonScalar.PrimeDistinct
