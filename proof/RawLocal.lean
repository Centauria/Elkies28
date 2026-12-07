import K28OrdinaryPresentation
import K28RawPrincipalRelations
import K28RowSixteenNorm

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RawLocal

/-- If `P` is the only prime over the rational prime `p` dividing a
principal ideal, then the `p`-adic order of the element norm computes the
exact multiplicity of `P`.  Higher multiplicities and ramification require
no separate argument. -/
theorem multiplicity_span_eq_of_norm
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Module.Finite ℤ S] [Module.Free ℤ S]
    (x : S) (hx : x ≠ 0) (P : HeightOneSpectrum S) (p e : ℕ) (hp : p.Prime)
    (hP : P.asIdeal.absNorm = p)
    (hother : ∀ Q : Ideal S, Q.IsMaximal → Q.under ℤ = Ideal.span {(p : ℤ)} →
      Q ≠ P.asIdeal → ¬ Q ∣ Ideal.span {x})
    (he : p ^ e ∣ (Algebra.norm ℤ x).natAbs)
    (he1 : ¬ p ^ (e + 1) ∣ (Algebra.norm ℤ x).natAbs) :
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
        FiniteMultiplicity.of_prime_left P.prime (by simpa [Ideal.span_singleton_eq_bot] using hx)
      exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self n) hPsucc
    apply hother Q hQmax hQunder hQne
    rw [hJ]
    exact dvd_mul_of_dvd_right hQJ _
  exact Nat.le_antisymm hnle hele

/-- A root congruence excludes every prime whose residual polynomial is
coprime to the selected linear factor. -/
theorem not_mem_of_coprime_eval
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Module.Finite ℤ S] [Module.Free ℤ S]
    (Q : Ideal S) (p : ℕ) (hp : p.Prime) (hQmax : Q.IsMaximal)
    (hQunder : Q.under ℤ = Ideal.span {(p : ℤ)})
    (θ : S) (b t n : ℤ) (hb : ¬ (p : ℤ) ∣ b)
    (hx : (n : S) * (p : S) - (b : S) * (θ - (t : S)) ∈ Q)
    (F : ℤ[X]) (hF : Ideal.Quotient.mk Q (aeval θ F) = 0)
    (hcoprime : IsCoprime (X - C (t : ZMod p))
      (F.map (Int.castRingHom (ZMod p)))) : False := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP (S ⧸ Q) p := {
    cast_eq_zero_iff := fun x => by
      change Ideal.Quotient.mk Q (x : S) = 0 ↔ p ∣ x
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hxmem : (x : ℤ) ∈ Q.under ℤ ↔ (x : S) ∈ Q := by
        simp only [Ideal.mem_under, map_natCast]
      rw [← hxmem, hQunder, Ideal.mem_span_singleton]
      exact_mod_cast (show (p : ℤ) ∣ (x : ℤ) ↔ p ∣ x by norm_cast) }
  letI := ZMod.algebra (S ⧸ Q) p
  have hpQ : (p : S) ∈ Q := by
    have hpQ' : (p : ℤ) ∈ Q.under ℤ := by
      rw [hQunder, Ideal.mem_span_singleton]
    simpa only [Ideal.mem_under, map_natCast] using hpQ'
  have hbQ : (b : S) ∉ Q := by
    intro hbQ
    apply hb
    rw [← Ideal.mem_span_singleton, ← hQunder, Ideal.mem_under]
    exact hbQ
  have hprod : (b : S) * (θ - (t : S)) ∈ Q := by
    have hs := Q.sub_mem (Q.mul_mem_left (n : S) hpQ) hx
    convert hs using 1 <;> abel
  have hθt : θ - (t : S) ∈ Q :=
    (hQmax.isPrime.mem_or_mem hprod).resolve_left hbQ
  have hcomm : (algebraMap (ZMod p) (S ⧸ Q)).comp (Int.castRingHom (ZMod p)) =
      (Ideal.Quotient.mk Q).comp (algebraMap ℤ S) := by
    ext z
    simp
  have htmap : algebraMap (ZMod p) (S ⧸ Q) (t : ZMod p) =
      Ideal.Quotient.mk Q (t : S) := by
    exact RingHom.congr_fun hcomm t
  have hlin : aeval (Ideal.Quotient.mk Q θ) (X - C (t : ZMod p)) = 0 := by
    have hz : Ideal.Quotient.mk Q (θ - (t : S)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hθt
    have heq : Ideal.Quotient.mk Q θ = Ideal.Quotient.mk Q (t : S) := by
      apply sub_eq_zero.mp
      simpa only [map_sub] using hz
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero]
    rw [htmap]
    exact heq
  have hF' : aeval (Ideal.Quotient.mk Q θ) (F.map (Int.castRingHom (ZMod p))) = 0 := by
    rw [← map_aeval_eq_aeval_map hcomm F θ]
    exact hF
  exact (aeval_ne_zero_of_isCoprime hcoprime (Ideal.Quotient.mk Q θ)).elim
    (fun h => h hlin) (fun h => h hF')

#print axioms Elkies28.K28RawLocal.multiplicity_span_eq_of_norm
#print axioms Elkies28.K28RawLocal.not_mem_of_coprime_eval

end Elkies28.K28RawLocal
