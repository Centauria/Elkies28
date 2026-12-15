import RouteE.Cert.Shared
import RouteE.RetainedPrefix
import RouteE.Cert.TreeLift
import K28SmallResidueTwo
import K28SmallResidueEleven
import K28SmallResidueThirteen
import K28Audit.AxiomCheck

/-!
# Coverage at the nine special rational primes

Each theorem uses a genuine maximal-order fibre exhaustion.  For 2, 3, 5, 17,
19 and 48463 the finite exhaustion is rebuilt here directly from the existing
`card_primesOver` theorem and the distinct `K28Special` columns.  For 7, 11 and
13 we use the existing linear/quadratic fibre pair: the quadratic factor has
absolute norm `p^2`, so the prime-norm hypothesis excludes it.  No external
root audit is used as a Lean proof.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.RouteE.Cert.Specials

noncomputable section

open Elkies28.K28Column Elkies28.K28OrdinaryPresentation
open Elkies28.K28PrimeThree Elkies28.K28Special

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-- Prime absolute norm forces a height-one prime to lie over the corresponding
rational prime. -/
theorem liesOver_span_of_absNorm_prime
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ) [Fact p.Prime]
    (habs : v.asIdeal.absNorm = p) :
    v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  let q : ℕ := (v.asIdeal.under ℤ).absNorm
  have hq : q.Prime := Nat.absNorm_under_prime v.asIdeal
  have hqp : q = p := by
    apply ((Nat.dvd_prime (Fact.out : p.Prime)).mp ?_).resolve_left hq.ne_one
    rw [← habs]
    exact Int.absNorm_under_dvd_absNorm v.asIdeal
  exact ⟨by simpa only [hqp] using (Ideal.over_def v.asIdeal (Ideal.span {(q : ℤ)}))⟩

/-- Membership form of `liesOver_span_of_absNorm_prime`. -/
theorem mem_primesOver_of_absNorm_prime
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ) [Fact p.Prime]
    (habs : v.asIdeal.absNorm = p) :
    v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  ⟨v.isPrime, liesOver_span_of_absNorm_prime v p habs⟩

/-- Prime absolute norm also forces inertia degree one. -/
theorem inertiaDeg_eq_one_of_absNorm_prime
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ) [Fact p.Prime]
    (habs : v.asIdeal.absNorm = p) :
    v.asIdeal.inertiaDeg ℤ = 1 := by
  letI : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    liesOver_span_of_absNorm_prime v p habs
  have h := Ideal.natAbs_pow_inertiaDeg (p : ℤ) v.asIdeal
  rw [habs] at h
  norm_num only [Int.natAbs_natCast] at h
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt (by simpa using h)

/-- A raw column and its raw coordinate identify its retained ordinary class. -/
theorem ordinaryClass_eq_of_mem_rawData {c : Column} (hc : c ∈ rawData)
    (i : Fin 92945) (hi : c.rawColumn = i.val)
    (j : Fin 92638) (hj : FullData.keep j = i) :
    ordinaryClass j = ordinaryClassOfPrime c.prime := by
  change Additive.ofMul (rawPrime (FullData.keep j)).classGroupMk =
    Additive.ofMul c.prime.classGroupMk
  rw [hj, K28RawPrimeLookup.rawPrime_of_mem hc i hi]

private theorem mem_rawData_c000_getElem (n : ℕ)
    (hn : n < Elkies28.K28C000.rawData.length) :
    Elkies28.K28C000.rawData[n] ∈ rawData :=
  Elkies28.RouteE.Cert.mem_rawData_of_mem_c000 (List.getElem_mem hn)

private theorem mem_rawData_c024_getElem (n : ℕ)
    (hn : n < Elkies28.K28C024.rawData.length) :
    Elkies28.K28C024.rawData[n] ∈ rawData :=
  Elkies28.RouteE.Cert.mem_rawData_of_mem_c024 (List.getElem_mem hn)

private theorem keep_self (n : ℕ) (hn : n < 41782) :
    FullData.keep ⟨n, by omega⟩ = (⟨n, by omega⟩ : Fin 92945) :=
  keep_eq_self (by omega) (keepCode_eq_self_of_lt n hn)

/-- Raw/retained coordinates for all special degree-one columns. -/
theorem ordinaryClass_column000 :
    ordinaryClass (0 : Fin 92638) = ordinaryClassOfPrime column000.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 0 (by rw [Elkies28.K28C000.rawData_length]; decide))
    0 rfl 0 (keep_self 0 (by omega))

theorem ordinaryClass_column001 :
    ordinaryClass (1 : Fin 92638) = ordinaryClassOfPrime column001.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 1 (by rw [Elkies28.K28C000.rawData_length]; decide))
    1 rfl 1 (keep_self 1 (by omega))

theorem ordinaryClass_column002 :
    ordinaryClass (2 : Fin 92638) = ordinaryClassOfPrime column002.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 2 (by rw [Elkies28.K28C000.rawData_length]; decide))
    2 rfl 2 (keep_self 2 (by omega))

theorem ordinaryClass_column003 :
    ordinaryClass (3 : Fin 92638) = ordinaryClassOfPrime column003.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 3 (by rw [Elkies28.K28C000.rawData_length]; decide))
    3 rfl 3 (keep_self 3 (by omega))

theorem ordinaryClass_column004 :
    ordinaryClass (4 : Fin 92638) = ordinaryClassOfPrime column004.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 4 (by rw [Elkies28.K28C000.rawData_length]; decide))
    4 rfl 4 (keep_self 4 (by omega))

theorem ordinaryClass_column005 :
    ordinaryClass (5 : Fin 92638) = ordinaryClassOfPrime column005.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 5 (by rw [Elkies28.K28C000.rawData_length]; decide))
    5 rfl 5 (keep_self 5 (by omega))

theorem ordinaryClass_column006 :
    ordinaryClass (6 : Fin 92638) = ordinaryClassOfPrime column006.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 6 (by rw [Elkies28.K28C000.rawData_length]; decide))
    6 rfl 6 (keep_self 6 (by omega))

theorem ordinaryClass_column007 :
    ordinaryClass (7 : Fin 92638) = ordinaryClassOfPrime column007.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 7 (by rw [Elkies28.K28C000.rawData_length]; decide))
    7 rfl 7 (keep_self 7 (by omega))

theorem ordinaryClass_column008 :
    ordinaryClass (8 : Fin 92638) = ordinaryClassOfPrime column008.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 8 (by rw [Elkies28.K28C000.rawData_length]; decide))
    8 rfl 8 (keep_self 8 (by omega))

theorem ordinaryClass_column009 :
    ordinaryClass (9 : Fin 92638) = ordinaryClassOfPrime column009.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 9 (by rw [Elkies28.K28C000.rawData_length]; decide))
    9 rfl 9 (keep_self 9 (by omega))

theorem ordinaryClass_column010 :
    ordinaryClass (10 : Fin 92638) = ordinaryClassOfPrime column010.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 10 (by rw [Elkies28.K28C000.rawData_length]; decide))
    10 rfl 10 (keep_self 10 (by omega))

theorem ordinaryClass_column011 :
    ordinaryClass (11 : Fin 92638) = ordinaryClassOfPrime column011.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 11 (by rw [Elkies28.K28C000.rawData_length]; decide))
    11 rfl 11 (keep_self 11 (by omega))

theorem ordinaryClass_column012 :
    ordinaryClass (12 : Fin 92638) = ordinaryClassOfPrime column012.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 12 (by rw [Elkies28.K28C000.rawData_length]; decide))
    12 rfl 12 (keep_self 12 (by omega))

theorem ordinaryClass_column013 :
    ordinaryClass (13 : Fin 92638) = ordinaryClassOfPrime column013.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 13 (by rw [Elkies28.K28C000.rawData_length]; decide))
    13 rfl 13 (keep_self 13 (by omega))

theorem ordinaryClass_column014 :
    ordinaryClass (14 : Fin 92638) = ordinaryClassOfPrime column014.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c000_getElem 14 (by rw [Elkies28.K28C000.rawData_length]; decide))
    14 rfl 14 (keep_self 14 (by omega))

theorem ordinaryClass_column4899 :
    ordinaryClass (4899 : Fin 92638) = ordinaryClassOfPrime column4899.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c024_getElem 99 (by rw [Elkies28.K28C024.rawData_length]; decide))
    4899 rfl 4899 (keep_self 4899 (by omega))

theorem ordinaryClass_column4900 :
    ordinaryClass (4900 : Fin 92638) = ordinaryClassOfPrime column4900.prime := by
  exact ordinaryClass_eq_of_mem_rawData
    (mem_rawData_c024_getElem 100 (by rw [Elkies28.K28C024.rawData_length]; decide))
    4900 rfl 4900 (keep_self 4900 (by omega))

/-- Distinct modular factors give distinct Kummer--Dedekind primes. -/
theorem primeQ_ne_of_map_ne {θ : 𝓞 K28Cubic.K} {p : ℕ} [Fact p.Prime]
    {Q₁ Q₂ : ℤ[X]} (hexp : ¬ p ∣ RingOfIntegers.exponent θ)
    (hQ₁ : Q₁.map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod θ p)
    (hQ₂ : Q₂.map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod θ p)
    (hne : Q₁.map (Int.castRingHom (ZMod p)) ≠ Q₂.map (Int.castRingHom (ZMod p))) :
    Elkies28.GeneralKummer.primeQ θ p Q₁ hexp hQ₁ ≠
      Elkies28.GeneralKummer.primeQ θ p Q₂ hexp hQ₂ := by
  intro h
  apply hne
  have hi : (Elkies28.GeneralKummer.primeOverQ θ p Q₁ hexp hQ₁).1 =
      (Elkies28.GeneralKummer.primeOverQ θ p Q₂ hexp hQ₂).1 :=
    congrArg HeightOneSpectrum.asIdeal h
  have hp : Elkies28.GeneralKummer.primeOverQ θ p Q₁ hexp hQ₁ =
      Elkies28.GeneralKummer.primeOverQ θ p Q₂ hexp hQ₂ := Subtype.ext hi
  have he := congrArg (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp) hp
  simp only [Elkies28.GeneralKummer.primeOverQ, Equiv.apply_symm_apply] at he
  exact congrArg Subtype.val he

private theorem qColumn_ne_of_residue_ne {θ : 𝓞 K28Cubic.K}
    {raw₁ raw₂ p n₁ n₂ : ℕ} [Fact p.Prime]
    (hexp : ¬ p ∣ RingOfIntegers.exponent θ)
    (hQ₁ : (Qadd n₁).map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod θ p)
    (hQ₂ : (Qadd n₂).map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod θ p)
    (hne : (n₁ : ZMod p) ≠ n₂) :
    (qColumn raw₁ p θ (Qadd n₁) hexp hQ₁).prime ≠
      (qColumn raw₂ p θ (Qadd n₂) hexp hQ₂).prime := by
  apply primeQ_ne_of_map_ne hexp hQ₁ hQ₂
  rw [Qadd_map, Qadd_map]
  intro h
  have he := congrArg (Polynomial.eval 0) h
  simp only [eval_add, eval_X, eval_C, zero_add] at he
  exact hne he

/-- Distinct translated roots give distinct genuine maximal-order primes. -/
theorem prime_ne_of_root_ne (p : ℕ) [Fact p.Prime] (t₁ t₂ : ℤ)
    (hexp : ¬ p ∣ RingOfIntegers.exponent theta)
    (ht₁ : Elkies28.K28GlobalPrime.hEval p (t₁ : ZMod p) = 0)
    (ht₂ : Elkies28.K28GlobalPrime.hEval p (t₂ : ZMod p) = 0)
    (hne : (t₁ : ZMod p) ≠ t₂) :
    Elkies28.K28GlobalPrime.prime p t₁ hexp ht₁ ≠
      Elkies28.K28GlobalPrime.prime p t₂ hexp ht₂ := by
  intro h
  apply hne
  have hi : (Elkies28.K28GlobalPrime.primeOver p t₁ hexp ht₁).1 =
      (Elkies28.K28GlobalPrime.primeOver p t₂ hexp ht₂).1 :=
    congrArg HeightOneSpectrum.asIdeal h
  have hp : Elkies28.K28GlobalPrime.primeOver p t₁ hexp ht₁ =
      Elkies28.K28GlobalPrime.primeOver p t₂ hexp ht₂ := Subtype.ext hi
  have he := congrArg (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp) hp
  simp only [Elkies28.K28GlobalPrime.primeOver, Equiv.apply_symm_apply] at he
  have hf := congrArg Subtype.val he
  change (Elkies28.K28GlobalPrime.linearLift t₁).map (Int.castRingHom (ZMod p)) =
    (Elkies28.K28GlobalPrime.linearLift t₂).map (Int.castRingHom (ZMod p)) at hf
  rw [Elkies28.K28GlobalPrime.linearLift_map, Elkies28.K28GlobalPrime.linearLift_map] at hf
  have hev := congrArg (Polynomial.eval 0) hf
  simpa using hev

private theorem primesOver_eq_of_subset_ncard (p : ℕ) [Fact p.Prime]
    (s : Set (Ideal (𝓞 K28Cubic.K)))
    (hs : s ⊆ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K))
    (hcard : s.ncard = ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K)).ncard) :
    (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) = s := by
  symm
  apply Set.eq_of_subset_of_ncard_le hs
  · rw [hcard]

private theorem column001_ideal_ne_column000_ideal :
    column001.prime.asIdeal ≠ column000.prime.asIdeal := by
  intro h
  have hi : Elkies28.K28DyadicRelation.dyadicThetaIdeal = Two.thetaAddOneIdeal := h
  have ht : theta ∈ Two.thetaAddOneIdeal := by
    rw [← hi]
    exact Elkies28.K28DyadicRelation.theta_mem_dyadicThetaIdeal
  have hsub := Two.thetaAddOneIdeal.sub_mem Two.thetaAddOne_mem ht
  have hone : (1 : 𝓞 K28Cubic.K) ∈ Two.thetaAddOneIdeal := by simpa using hsub
  exact Two.thetaAddOnePrime.isPrime.ne_top (Two.thetaAddOneIdeal.eq_top_iff_one.mpr hone)

private theorem column002_ne_column003 : column002.prime ≠ column003.prime := by
  exact prime_ne_of_root_ne 3 2 1 not_three_dvd_exponent (by decide) (by decide) (by decide)

private theorem column002_ne_column004 : column002.prime ≠ column004.prime := by
  exact prime_ne_of_root_ne 3 2 0 not_three_dvd_exponent (by decide) (by decide) (by decide)

private theorem column003_ne_column004 : column003.prime ≠ column004.prime := by
  exact prime_ne_of_root_ne 3 1 0 not_three_dvd_exponent (by decide) (by decide) (by decide)

private theorem column005_ne_column006 : column005.prime ≠ column006.prime := by
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact qColumn_ne_of_residue_ne Elkies28.K28PrimeFive.not_five_dvd_exponent_eta
    Five.mem4 Five.mem2 (by decide)

private theorem column005_ne_column007 : column005.prime ≠ column007.prime := by
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact qColumn_ne_of_residue_ne Elkies28.K28PrimeFive.not_five_dvd_exponent_eta
    Five.mem4 Five.mem3 (by decide)

private theorem column006_ne_column007 : column006.prime ≠ column007.prime := by
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact qColumn_ne_of_residue_ne Elkies28.K28PrimeFive.not_five_dvd_exponent_eta
    Five.mem2 Five.mem3 (by decide)

private theorem column011_ne_column012 : column011.prime ≠ column012.prime := by
  letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact qColumn_ne_of_residue_ne Elkies28.IntermediatePrimes.not_seventeen_dvd_exponent_delta
    Seventeen.mem4 Seventeen.mem9 (by decide)

private theorem column013_ne_column014 : column013.prime ≠ column014.prime := by
  letI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact qColumn_ne_of_residue_ne Elkies28.IntermediatePrimes.not_nineteen_dvd_exponent_delta
    Nineteen.mem4 Nineteen.mem18 (by decide)

private theorem column4899_ne_column4900 : column4899.prime ≠ column4900.prime := by
  letI : Fact (Nat.Prime 48463) := ⟨by norm_num⟩
  exact prime_ne_of_root_ne 48463 5956 36551
    Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent (by decide) (by decide) (by decide)

/-- Exact special-column fibre above 2, from the project's cardinality theorem. -/
theorem primesOver_two_eq_special_pair :
    (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {column001.prime.asIdeal, column000.prime.asIdeal} := by
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply primesOver_eq_of_subset_ncard 2
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact column001.mem_primesOver
    · exact column000.mem_primesOver
  · norm_num only [Nat.cast_ofNat]
    rw [Set.ncard_pair column001_ideal_ne_column000_ideal, ← Nat.card_coe_set_eq,
      Elkies28.K28PrimeTwo.card_primesOver_two]

/-- Exact special-column fibre above 3. -/
theorem primesOver_three_eq_special_triple :
    (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {column002.prime.asIdeal, column003.prime.asIdeal, column004.prime.asIdeal} := by
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  apply primesOver_eq_of_subset_ncard 3
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl
    · exact column002.mem_primesOver
    · exact column003.mem_primesOver
    · exact column004.mem_primesOver
  · norm_num only [Nat.cast_ofNat]
    rw [Set.ncard_eq_three.mpr ⟨column002.prime.asIdeal, column003.prime.asIdeal,
      column004.prime.asIdeal,
      fun h => column002_ne_column003 (HeightOneSpectrum.ext h),
      fun h => column002_ne_column004 (HeightOneSpectrum.ext h),
      fun h => column003_ne_column004 (HeightOneSpectrum.ext h), rfl⟩,
      ← Nat.card_coe_set_eq, card_primesOver_three]

/-- Exact special-column fibre above 5. -/
theorem primesOver_five_eq_special_triple :
    (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {column005.prime.asIdeal, column006.prime.asIdeal, column007.prime.asIdeal} := by
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply primesOver_eq_of_subset_ncard 5
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl
    · exact column005.mem_primesOver
    · exact column006.mem_primesOver
    · exact column007.mem_primesOver
  · norm_num only [Nat.cast_ofNat]
    rw [Set.ncard_eq_three.mpr ⟨column005.prime.asIdeal, column006.prime.asIdeal,
      column007.prime.asIdeal,
      fun h => column005_ne_column006 (HeightOneSpectrum.ext h),
      fun h => column005_ne_column007 (HeightOneSpectrum.ext h),
      fun h => column006_ne_column007 (HeightOneSpectrum.ext h), rfl⟩,
      ← Nat.card_coe_set_eq, Elkies28.K28PrimeFive.card_primesOver_five]

/-- Exact special-column fibre above 17. -/
theorem primesOver_seventeen_eq_special_pair :
    (Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {column011.prime.asIdeal, column012.prime.asIdeal} := by
  letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  apply primesOver_eq_of_subset_ncard 17
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact column011.mem_primesOver
    · exact column012.mem_primesOver
  · norm_num only [Nat.cast_ofNat]
    rw [Set.ncard_pair (fun h => column011_ne_column012 (HeightOneSpectrum.ext h)),
      ← Nat.card_coe_set_eq, Elkies28.IntermediatePrimes.card_primesOver_seventeen]

/-- Exact special-column fibre above 19. -/
theorem primesOver_nineteen_eq_special_pair :
    (Ideal.span {(19 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {column013.prime.asIdeal, column014.prime.asIdeal} := by
  letI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  apply primesOver_eq_of_subset_ncard 19
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact column013.mem_primesOver
    · exact column014.mem_primesOver
  · norm_num only [Nat.cast_ofNat]
    rw [Set.ncard_pair (fun h => column013_ne_column014 (HeightOneSpectrum.ext h)),
      ← Nat.card_coe_set_eq, Elkies28.IntermediatePrimes.card_primesOver_nineteen]

/-- Exact special-column fibre above 48463. -/
theorem primesOver_48463_eq_special_pair :
    (Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {column4899.prime.asIdeal, column4900.prime.asIdeal} := by
  letI : Fact (Nat.Prime 48463) := ⟨by norm_num⟩
  apply primesOver_eq_of_subset_ncard 48463
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact column4899.mem_primesOver
    · exact column4900.mem_primesOver
  · norm_num only [Nat.cast_ofNat]
    rw [Set.ncard_pair (fun h => column4899_ne_column4900 (HeightOneSpectrum.ext h)),
      ← Nat.card_coe_set_eq, Elkies28.K28RepeatedRoots.Big48463.card_primesOver]

/-- The three residue-two linear primes are definitionally their raw columns. -/
theorem prime7_one_eq_column008 :
    Elkies28.K28SmallResidueTwo.Seven.vOne = column008.prime := by rfl

theorem prime11_one_eq_column009 :
    Elkies28.K28SmallResidueTwo.Eleven.vOne = column009.prime := by rfl

theorem prime13_one_eq_column010 :
    Elkies28.K28SmallResidueTwo.Thirteen.vOne = column010.prime := by rfl

/-- Both genuine primes above 2 are represented by retained columns 0 and 1. -/
theorem cover_2 : PrimeCover 2 := by
  intro hp v habs
  letI : Fact (Nat.Prime 2) := ⟨hp⟩
  have hm := mem_primesOver_of_absNorm_prime v 2 habs
  norm_num only [Nat.cast_ofNat] at hm
  rw [primesOver_two_eq_special_pair] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | hm
  · refine ⟨1, ?_⟩
    rw [show v = column001.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column001
  · refine ⟨0, ?_⟩
    rw [show v = column000.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column000

/-- All three degree-one primes above 3 are retained at columns 2, 3 and 4. -/
theorem cover_3 : PrimeCover 3 := by
  intro hp v habs
  letI : Fact (Nat.Prime 3) := ⟨hp⟩
  have hm := mem_primesOver_of_absNorm_prime v 3 habs
  norm_num only [Nat.cast_ofNat] at hm
  rw [primesOver_three_eq_special_triple] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | hm | hm
  · refine ⟨2, ?_⟩
    rw [show v = column002.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column002
  · refine ⟨3, ?_⟩
    rw [show v = column003.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column003
  · refine ⟨4, ?_⟩
    rw [show v = column004.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column004

/-- All three degree-one primes above 5 are retained at columns 5, 6 and 7. -/
theorem cover_5 : PrimeCover 5 := by
  intro hp v habs
  letI : Fact (Nat.Prime 5) := ⟨hp⟩
  have hm := mem_primesOver_of_absNorm_prime v 5 habs
  norm_num only [Nat.cast_ofNat] at hm
  rw [primesOver_five_eq_special_triple] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | hm | hm
  · refine ⟨5, ?_⟩
    rw [show v = column005.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column005
  · refine ⟨6, ?_⟩
    rw [show v = column006.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column006
  · refine ⟨7, ?_⟩
    rw [show v = column007.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column007

/-- The inertia-two prime above 7 cannot have absolute norm 7; the sole
possible degree-one prime is retained at column 8. -/
theorem cover_7 : PrimeCover 7 := by
  intro hp v habs
  letI : Fact (Nat.Prime 7) := ⟨hp⟩
  have hm := mem_primesOver_of_absNorm_prime v 7 habs
  norm_num only [Nat.cast_ofNat] at hm
  rw [Elkies28.K28SmallResidueTwo.Seven.primesOverSeven_eq_pair] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | hm
  · refine ⟨8, ?_⟩
    rw [show v = Elkies28.K28SmallResidueTwo.Seven.vOne from HeightOneSpectrum.ext hm,
      prime7_one_eq_column008]
    exact ordinaryClass_column008
  · have hv : v = Elkies28.K28SmallResidueTwo.Seven.vTwo := HeightOneSpectrum.ext hm
    have hone := inertiaDeg_eq_one_of_absNorm_prime v 7 habs
    rw [hv, Elkies28.K28SmallResidueTwo.Seven.vTwo_inertia] at hone
    norm_num at hone

/-- The inertia-two prime above 11 is excluded by absolute norm; the sole
possible degree-one prime is retained at column 9. -/
theorem cover_11 : PrimeCover 11 := by
  intro hp v habs
  letI : Fact (Nat.Prime 11) := ⟨hp⟩
  have hm := mem_primesOver_of_absNorm_prime v 11 habs
  norm_num only [Nat.cast_ofNat] at hm
  rw [Elkies28.K28SmallResidueTwo.Eleven.primesOverEleven_eq_pair] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | hm
  · refine ⟨9, ?_⟩
    rw [show v = Elkies28.K28SmallResidueTwo.Eleven.vOne from HeightOneSpectrum.ext hm,
      prime11_one_eq_column009]
    exact ordinaryClass_column009
  · have hv : v = Elkies28.K28SmallResidueTwo.Eleven.vTwo := HeightOneSpectrum.ext hm
    have hone := inertiaDeg_eq_one_of_absNorm_prime v 11 habs
    rw [hv, Elkies28.K28SmallResidueTwo.Eleven.vTwo_inertia] at hone
    norm_num at hone

/-- The inertia-two prime above 13 is excluded by absolute norm; the sole
possible degree-one prime is retained at column 10. -/
theorem cover_13 : PrimeCover 13 := by
  intro hp v habs
  letI : Fact (Nat.Prime 13) := ⟨hp⟩
  have hm := mem_primesOver_of_absNorm_prime v 13 habs
  norm_num only [Nat.cast_ofNat] at hm
  rw [Elkies28.K28SmallResidueTwo.Thirteen.primesOverThirteen_eq_pair] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | hm
  · refine ⟨10, ?_⟩
    rw [show v = Elkies28.K28SmallResidueTwo.Thirteen.vOne from HeightOneSpectrum.ext hm,
      prime13_one_eq_column010]
    exact ordinaryClass_column010
  · have hv : v = Elkies28.K28SmallResidueTwo.Thirteen.vTwo := HeightOneSpectrum.ext hm
    have hone := inertiaDeg_eq_one_of_absNorm_prime v 13 habs
    rw [hv, Elkies28.K28SmallResidueTwo.Thirteen.vTwo_inertia] at hone
    norm_num at hone

/-- The repeated and simple degree-one primes above 17 are columns 11 and 12. -/
theorem cover_17 : PrimeCover 17 := by
  intro hp v habs
  letI : Fact (Nat.Prime 17) := ⟨hp⟩
  have hm := mem_primesOver_of_absNorm_prime v 17 habs
  norm_num only [Nat.cast_ofNat] at hm
  rw [primesOver_seventeen_eq_special_pair] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | hm
  · refine ⟨11, ?_⟩
    rw [show v = column011.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column011
  · refine ⟨12, ?_⟩
    rw [show v = column012.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column012

/-- The simple and repeated degree-one primes above 19 are columns 13 and 14. -/
theorem cover_19 : PrimeCover 19 := by
  intro hp v habs
  letI : Fact (Nat.Prime 19) := ⟨hp⟩
  have hm := mem_primesOver_of_absNorm_prime v 19 habs
  norm_num only [Nat.cast_ofNat] at hm
  rw [primesOver_nineteen_eq_special_pair] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | hm
  · refine ⟨13, ?_⟩
    rw [show v = column013.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column013
  · refine ⟨14, ?_⟩
    rw [show v = column014.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column014

/-- The repeated and simple degree-one primes above 48463 are retained at raw
(and, by the retained-prefix theorem, retained) coordinates 4899 and 4900. -/
theorem cover_48463 : PrimeCover 48463 := by
  intro hp v habs
  letI : Fact (Nat.Prime 48463) := ⟨hp⟩
  have hm := mem_primesOver_of_absNorm_prime v 48463 habs
  norm_num only [Nat.cast_ofNat] at hm
  rw [primesOver_48463_eq_special_pair] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | hm
  · refine ⟨4899, ?_⟩
    rw [show v = column4899.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column4899
  · refine ⟨4900, ?_⟩
    rw [show v = column4900.prime from HeightOneSpectrum.ext hm]
    exact ordinaryClass_column4900

#print sig cover_2
#print sig cover_3
#print sig cover_5
#print sig cover_7
#print sig cover_11
#print sig cover_13
#print sig cover_17
#print sig cover_19
#print sig cover_48463

assert_axioms_only cover_2
assert_axioms_only cover_3
assert_axioms_only cover_5
assert_axioms_only cover_7
assert_axioms_only cover_11
assert_axioms_only cover_13
assert_axioms_only cover_17
assert_axioms_only cover_19
assert_axioms_only cover_48463

end
end Elkies28.RouteE.Cert.Specials
