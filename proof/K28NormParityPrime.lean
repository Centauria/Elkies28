import K28NormParity
import BKLocalConstants

/-! Real-prime interpretation of the arithmetic labels in a checked row. -/

open NumberField Polynomial IsDedekindDomain

namespace Elkies28.K28NormParity

open K28PrimeThree K28KummerWitnessData K28LinearFactorNorm

noncomputable section

abbrev O := 𝓞 K28Cubic.K

/-- The exceptional rational primes for the power basis are contained in the
nine small and three large rational supports. -/
theorem not_dvd_exponent_of_ordinary (p : ℕ) (hp : p.Prime)
    (hs : ¬ p ∣ smallBase) (hl : ¬ p ∣ largeBase) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent theta := by
  intro h
  have hd := h.trans (exponent_dvd_norm_derivative theta theta_generates)
  rw [norm_derivative_int] at hd
  have hdiv : (4 * K28Cubic.cubA ^ 3 + 27 * K28Cubic.cubC ^ 2).natAbs ∣
      smallBase ^ 32 * largeBase := by decide
  rcases (hp.dvd_mul).mp (hd.trans hdiv) with h | h
  · exact hs (hp.dvd_of_dvd_pow h)
  · exact hl h

/-- The rational prime of a specified height-one prime of the maximal order. -/
abbrev below (v : HeightOneSpectrum O) := (v.asIdeal.under ℤ).absNorm

theorem below_prime (v : HeightOneSpectrum O) : (below v).Prime :=
  Nat.absNorm_under_prime v.asIdeal

private theorem int_mem_iff (v : HeightOneSpectrum O) {p : ℕ} (hp : below v = p) (d : ℤ) :
    (d : O) ∈ v.asIdeal ↔ (p : ℤ) ∣ d := by
  rw [Int.cast_mem_ideal_iff]
  exact Iff.of_eq (congrArg (fun q : ℕ => (q : ℤ) ∣ d) hp)

/-- A label is interpreted by the actual ideal-membership test `θ - r ∈ v`.
The label modulus need not be prime; any rational prime dividing it works. -/
theorem sub_mul_mem_iff (v : HeightOneSpectrum O) {p : ℕ} (hp : below v = p)
    (s b : ℤ) (r : ℕ) (hb : ¬(p : ℤ) ∣ b) (hd : (p : ℤ) ∣ s - b * (r : ℤ)) :
    ((s : O) - (b : O) * theta ∈ v.asIdeal) ↔ theta - (r : O) ∈ v.asIdeal := by
  have hmod : (s : O) - (b : O) * (r : O) ∈ v.asIdeal := by
    exact_mod_cast (int_mem_iff v hp (s - b * (r : ℤ))).mpr hd
  have hb' : (b : O) ∉ v.asIdeal := fun h => hb ((int_mem_iff v hp b).mp h)
  have heq : (b : O) * (theta - (r : O)) =
      ((s : O) - (b : O) * (r : O)) - ((s : O) - (b : O) * theta) := by ring
  constructor
  · intro hm
    have hx : (b : O) * (theta - (r : O)) ∈ v.asIdeal := by
      rw [heq]
      exact v.asIdeal.sub_mem hmod hm
    exact (v.isPrime.mem_or_mem hx).resolve_left hb'
  · intro hm
    have hx := v.asIdeal.mul_mem_left (b : O) hm
    rw [heq] at hx
    simpa using v.asIdeal.sub_mem hmod hx

private theorem theta_cubic : theta ^ 3 + (K28Cubic.cubA : O) * theta +
    (K28Cubic.cubC : O) = 0 := by
  apply RingOfIntegers.ext
  simpa only [map_add, map_pow, map_mul, map_zero, map_intCast, theta_coe] using root_cubic

private theorem isRoot_of_sub_mem (v : HeightOneSpectrum O) {p : ℕ} (hp : below v = p)
    (r : ℕ) (hm : theta - (r : O) ∈ v.asIdeal) :
    (K28Cubic.h.map (Int.castRingHom (ZMod p))).IsRoot (r : ZMod p) := by
  have hm' := v.asIdeal.mul_mem_right
    (theta ^ 2 + (r : O) * theta + (r : O) ^ 2 + (K28Cubic.cubA : O)) hm
  have hval : -((r : O) ^ 3 + (K28Cubic.cubA : O) * (r : O) + (K28Cubic.cubC : O)) ∈ v.asIdeal := by
    convert hm' using 1
    linear_combination -theta_cubic
  have hdiv : (p : ℤ) ∣ (r : ℤ) ^ 3 + K28Cubic.cubA * (r : ℤ) + K28Cubic.cubC := by
    apply (int_mem_iff v hp _).mp
    push_cast
    simpa using v.asIdeal.neg_mem hval
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
  simpa [Polynomial.IsRoot, K28Cubic.h, map_add, map_mul, map_pow] using hz

private theorem exists_residue (p : ℕ) [Fact p.Prime] (s b : ℤ) (hb : ¬(p : ℤ) ∣ b) :
    ∃ r : ℕ, (p : ℤ) ∣ s - b * (r : ℤ) := by
  let q : ZMod p := (s : ZMod p) / (b : ZMod p)
  refine ⟨q.val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  have hbn : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [q]
  rw [mul_comm, div_mul_cancel₀ _ hbn, sub_self]

/-- If a small-scalar linear relation at an ordinary rational prime lies in a
real prime, the prime has absolute norm `p` and is the unique prime over `p`
containing that relation. Neither assertion is inferred just from a norm. -/
theorem norm_and_unique_of_linear_mem (p : ℕ) [Fact p.Prime]
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent theta)
    (v : HeightOneSpectrum O) (hp : below v = p) (s b : ℤ)
    (hb : ¬(p : ℤ) ∣ b) (hm : (s : O) - (b : O) * theta ∈ v.asIdeal) :
    v.asIdeal.absNorm = p ∧ ∀ w : HeightOneSpectrum O, below w = p →
      (s : O) - (b : O) * theta ∈ w.asIdeal → w = v := by
  obtain ⟨r, hd⟩ := exists_residue p s b hb
  have hv := (sub_mul_mem_iff v hp s b r hb hd).mp hm
  have hroot := isRoot_of_sub_mem v hp r hv
  let Q : ℤ[X] := X - C (r : ℤ)
  have hQmod : X - C (r : ZMod p) ∈ NumberField.RingOfIntegers.monicFactorsMod theta p := by
    rw [NumberField.RingOfIntegers.mem_monicFactorsMod_iff, minpoly_theta]
    exact ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.mpr hroot⟩
  have hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod theta p := by
    simpa [Q] using hQmod
  let I := (Ideal.primesOverSpanEquivMonicFactorsMod hexp).symm ⟨_, hQ⟩
  let P : HeightOneSpectrum O :=
    ⟨I, I.prop.1, Ideal.ne_bot_of_mem_primesOver
      (p := Ideal.span {(p : ℤ)}) (by simp [NeZero.ne p]) I.prop⟩
  have hP : P.asIdeal = Ideal.span {(p : O), theta - (r : O)} := by
    simpa [P, I, Q] using Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hexp hQ
  have hident (w : HeightOneSpectrum O) (hw : below w = p)
      (hmw : (s : O) - (b : O) * theta ∈ w.asIdeal) : P = w := by
    apply HeightOneSpectrum.ext
    apply (P.isPrime.isMaximal P.ne_bot).eq_of_le w.isPrime.ne_top
    rw [hP, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · exact_mod_cast (int_mem_iff w hw (p : ℤ)).mpr (dvd_refl _)
    · exact (sub_mul_mem_iff w hw s b r hb hd).mp hmw
  refine ⟨?_, fun w hw hmw => (hident w hw hmw).symm.trans (hident v hp hm)⟩
  rw [← hident v hp hm]
  have hfp : P.asIdeal.inertiaDeg ℤ = 1 := by
    change (I : Ideal O).inertiaDeg ℤ = 1
    refine (Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply hexp hQ).trans ?_
    rw [show Q.map (Int.castRingHom (ZMod p)) = X - C (r : ZMod p) by simp [Q],
      natDegree_X_sub_C]
  let : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := I.prop.2
  rw [← Ideal.pow_inertiaDeg p P.asIdeal, hfp, pow_one]

#print sig not_dvd_exponent_of_ordinary
#print sig sub_mul_mem_iff
#print sig norm_and_unique_of_linear_mem
#print axioms not_dvd_exponent_of_ordinary
#print axioms sub_mul_mem_iff
#print axioms norm_and_unique_of_linear_mem

end

end Elkies28.K28NormParity
