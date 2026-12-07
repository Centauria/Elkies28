import K28GlobalPrime

/-!
# Scalar relations from a fully split cubic fibre

Three distinct roots of the translated K28 cubic give a full split fibre.
This file isolates the ideal arithmetic from the literal CSR indexing.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ScalarFibre

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28GlobalPrime

/-- Certified data for three distinct simple roots above one rational prime.
The complete factorization is proved from the roots and their distinctness;
it is not an additional hypothesis. -/
structure SplitData (p : ℕ) [Fact p.Prime] where
  t0 : ℤ
  t1 : ℤ
  t2 : ℤ
  exponent : ¬ p ∣ RingOfIntegers.exponent theta
  root0 : hEval p (t0 : ZMod p) = 0
  root1 : hEval p (t1 : ZMod p) = 0
  root2 : hEval p (t2 : ZMod p) = 0
  ne01 : (t0 : ZMod p) ≠ t1
  ne02 : (t0 : ZMod p) ≠ t2
  ne12 : (t1 : ZMod p) ≠ t2

namespace SplitData

variable {p : ℕ} [Fact p.Prime] (d : SplitData p)

lemma eval_map_h (t : ℤ) :
    (K28Cubic.h.map (Int.castRingHom (ZMod p))).eval (t : ZMod p) = hEval p t := by
  simp [K28Cubic.h, hEval, eval_add, eval_mul, eval_pow]

/-- Three distinct roots of the monic cubic determine its full factorization. -/
theorem factor_of_roots : K28Cubic.h.map (Int.castRingHom (ZMod p)) =
    (X - C (d.t0 : ZMod p)) * ((X - C (d.t1 : ZMod p)) * (X - C (d.t2 : ZMod p))) := by
  let f := K28Cubic.h.map (Int.castRingHom (ZMod p))
  let s : Finset (ZMod p) := {(d.t0 : ZMod p), (d.t1 : ZMod p), (d.t2 : ZMod p)}
  have hm : f.Monic := K28Cubic.h_monic.map _
  have hn : f.natDegree = 3 := by
    rw [show f = K28Cubic.h.map (Int.castRingHom (ZMod p)) from rfl,
      K28Cubic.h_monic.natDegree_map]
    unfold K28Cubic.h
    compute_degree!
  have hcard : s.card = 3 := by
    simp [s, d.ne01, d.ne02, d.ne12]
  have hroots : f.roots = s.val := by
    apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero _ _ hm.ne_zero
    · intro x hx
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ((eval_map_h (p := p) d.t0)).trans d.root0
      · exact ((eval_map_h (p := p) d.t1)).trans d.root1
      · exact ((eval_map_h (p := p) d.t2)).trans d.root2
    · rw [hn, hcard]
  have hrc : f.roots.card = f.natDegree := by rw [hroots, ← Finset.card_def, hcard, hn]
  have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hrc
  rw [hroots] at hp
  change f = _
  rw [← hp]
  simp [s, d.ne01, d.ne02, d.ne12]

/-- The three linear factors as a multiset. -/
def factors : Multiset ((ZMod p)[X]) :=
  (X - C (d.t0 : ZMod p)) ::ₘ (X - C (d.t1 : ZMod p)) ::ₘ
    (X - C (d.t2 : ZMod p)) ::ₘ 0

lemma h_map : K28Cubic.h.map (Int.castRingHom (ZMod p)) = d.factors.prod := by
  simpa [factors, mul_assoc] using d.factor_of_roots

lemma normalizedFactors_h_map :
    normalizedFactors (K28Cubic.h.map (Int.castRingHom (ZMod p))) = d.factors := by
  have hi : ∀ q ∈ d.factors, Irreducible q := by
    intro q hq
    simp only [factors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
    · exact irreducible_X_sub_C _
  rw [d.h_map, normalizedFactors_prod_eq d.factors hi]
  simp only [factors, Multiset.map_cons, Multiset.map_zero]
  rw [(monic_X_sub_C (d.t0 : ZMod p)).normalize_eq_self,
    (monic_X_sub_C (d.t1 : ZMod p)).normalize_eq_self,
    (monic_X_sub_C (d.t2 : ZMod p)).normalize_eq_self]

lemma linear_mem0 : (linearLift d.t0).map (Int.castRingHom (ZMod p)) ∈
    RingOfIntegers.monicFactorsMod theta p := by
  change (linearLift d.t0).map (Int.castRingHom (ZMod p)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod p)))).toFinset
  rw [minpoly_theta, d.normalizedFactors_h_map, linearLift_map]
  simp [factors]

lemma linear_mem1 : (linearLift d.t1).map (Int.castRingHom (ZMod p)) ∈
    RingOfIntegers.monicFactorsMod theta p := by
  change (linearLift d.t1).map (Int.castRingHom (ZMod p)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod p)))).toFinset
  rw [minpoly_theta, d.normalizedFactors_h_map, linearLift_map]
  simp [factors]

lemma linear_mem2 : (linearLift d.t2).map (Int.castRingHom (ZMod p)) ∈
    RingOfIntegers.monicFactorsMod theta p := by
  change (linearLift d.t2).map (Int.castRingHom (ZMod p)) ∈
    (normalizedFactors ((minpoly ℤ theta).map (Int.castRingHom (ZMod p)))).toFinset
  rw [minpoly_theta, d.normalizedFactors_h_map, linearLift_map]
  simp [factors]

/-- The three primes as points of the `primesOver` subtype. -/
noncomputable def P0 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primeOver p d.t0 d.exponent d.root0
noncomputable def P1 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primeOver p d.t1 d.exponent d.root1
noncomputable def P2 : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  primeOver p d.t2 d.exponent d.root2

/-- The same primes in the height-one spectrum. -/
noncomputable def v0 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  prime p d.t0 d.exponent d.root0
noncomputable def v1 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  prime p d.t1 d.exponent d.root1
noncomputable def v2 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  prime p d.t2 d.exponent d.root2

lemma factors01_ne : (X - C (d.t0 : ZMod p)) ≠ X - C (d.t1 : ZMod p) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (d.t0 : ZMod p) = d.t1 := by simpa using h'
  exact d.ne01 he

lemma factors02_ne : (X - C (d.t0 : ZMod p)) ≠ X - C (d.t2 : ZMod p) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (d.t0 : ZMod p) = d.t2 := by simpa using h'
  exact d.ne02 he

lemma factors12_ne : (X - C (d.t1 : ZMod p)) ≠ X - C (d.t2 : ZMod p) := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  have he : (d.t1 : ZMod p) = d.t2 := by simpa using h'
  exact d.ne12 he

lemma P0_ramification : d.P0.1.ramificationIdx ℤ = 1 := by
  dsimp only [P0, primeOver]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    d.exponent d.linear_mem0, minpoly_theta, linearLift_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    d.normalizedFactors_h_map, (monic_X_sub_C (d.t0 : ZMod p)).normalize_eq_self]
  simp only [factors]
  rw [Multiset.count_cons_self, Multiset.count_cons_of_ne d.factors01_ne,
    Multiset.count_cons_of_ne d.factors02_ne, Multiset.count_zero]

lemma P1_ramification : d.P1.1.ramificationIdx ℤ = 1 := by
  dsimp only [P1, primeOver]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    d.exponent d.linear_mem1, minpoly_theta, linearLift_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    d.normalizedFactors_h_map, (monic_X_sub_C (d.t1 : ZMod p)).normalize_eq_self]
  simp only [factors]
  rw [Multiset.count_cons_of_ne d.factors01_ne.symm, Multiset.count_cons_self,
    Multiset.count_cons_of_ne d.factors12_ne, Multiset.count_zero]

lemma P2_ramification : d.P2.1.ramificationIdx ℤ = 1 := by
  dsimp only [P2, primeOver]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    d.exponent d.linear_mem2, minpoly_theta, linearLift_map,
    multiplicity_eq_count_normalizedFactors (irreducible_X_sub_C _),
    d.normalizedFactors_h_map, (monic_X_sub_C (d.t2 : ZMod p)).normalize_eq_self]
  simp only [factors]
  rw [Multiset.count_cons_of_ne d.factors02_ne.symm,
    Multiset.count_cons_of_ne d.factors12_ne.symm, Multiset.count_cons_self,
    Multiset.count_zero]

/-- The displayed three ideals exhaust the fibre. -/
lemma primesOver_eq : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) =
    {d.P0.1, d.P1.1, d.P2.1} := by
  classical
  ext P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    let P' : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨P, hP⟩
    have hf := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent P').2
    change (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent P' :
      (ZMod p)[X]) ∈ (normalizedFactors ((minpoly ℤ theta).map
        (Int.castRingHom (ZMod p)))).toFinset at hf
    rw [minpoly_theta, d.normalizedFactors_h_map] at hf
    have hf' : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent P' :
        (ZMod p)[X]) = X - C (d.t0 : ZMod p) ∨
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent P' :
        (ZMod p)[X]) = X - C (d.t1 : ZMod p) ∨
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent P' :
        (ZMod p)[X]) = X - C (d.t2 : ZMod p) := by
      simpa [factors] using hf
    rcases hf' with h0 | h1 | h2
    · have hs : P' = d.P0 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent).injective
        apply Subtype.ext
        simpa [P0, primeOver, linearLift_map] using h0
      exact Or.inl (congrArg Subtype.val hs)
    · have hs : P' = d.P1 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent).injective
        apply Subtype.ext
        simpa [P1, primeOver, linearLift_map] using h1
      exact Or.inr (Or.inl (congrArg Subtype.val hs))
    · have hs : P' = d.P2 := by
        apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent).injective
        apply Subtype.ext
        simpa [P2, primeOver, linearLift_map] using h2
      exact Or.inr (Or.inr (congrArg Subtype.val hs))
  · intro hP
    rcases hP with rfl | hP
    · exact d.P0.2
    rcases hP with rfl | hP
    · exact d.P1.2
    subst P
    exact d.P2.2

lemma P0_ne_P1 : d.P0.1 ≠ d.P1.1 := by
  intro h
  have hs : d.P0 = d.P1 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent z : (ZMod p)[X])) hs
  exact d.factors01_ne (by simpa [P0, P1, primeOver, linearLift_map] using he)

lemma P0_ne_P2 : d.P0.1 ≠ d.P2.1 := by
  intro h
  have hs : d.P0 = d.P2 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent z : (ZMod p)[X])) hs
  exact d.factors02_ne (by simpa [P0, P2, primeOver, linearLift_map] using he)

lemma P1_ne_P2 : d.P1.1 ≠ d.P2.1 := by
  intro h
  have hs : d.P1 = d.P2 := Subtype.ext h
  have he := congrArg (fun z : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) =>
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent z : (ZMod p)[X])) hs
  exact d.factors12_ne (by simpa [P1, P2, primeOver, linearLift_map] using he)

lemma span_ne_bot (d : SplitData p) : Ideal.span {(p : ℤ)} ≠ 0 := by
  simpa using (Fact.out : p.Prime).ne_zero

/-- The genuine integral principal-ideal factorization of a split scalar. -/
theorem scalar_factorization : Ideal.span {(p : 𝓞 K28Cubic.K)} =
    d.P0.1 * d.P1.1 * d.P2.1 := by
  classical
  letI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by
      have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      exact_mod_cast hp)).mpr
        (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))).isMaximal d.span_ne_bot
  have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (S := ℤ) (p := Ideal.span {(p : ℤ)}) d.span_ne_bot
  rw [Ideal.map_span] at hmap
  simp only [Set.image_singleton, map_natCast] at hmap
  simp only [d.primesOver_eq, Set.toFinset_insert, Set.toFinset_singleton] at hmap
  simpa [d.P0_ramification, d.P1_ramification, d.P2_ramification,
    d.P0_ne_P1, d.P0_ne_P2, d.P1_ne_P2, mul_assoc] using hmap

lemma P0_nonzero : d.P0.1 ∈ (Ideal (𝓞 K28Cubic.K))⁰ :=
  mem_nonZeroDivisors_of_ne_zero
    (Ideal.ne_bot_of_mem_primesOver (by
      have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      simpa using hp) d.P0.2)
lemma P1_nonzero : d.P1.1 ∈ (Ideal (𝓞 K28Cubic.K))⁰ :=
  mem_nonZeroDivisors_of_ne_zero
    (Ideal.ne_bot_of_mem_primesOver (by
      have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      simpa using hp) d.P1.2)
lemma P2_nonzero : d.P2.1 ∈ (Ideal (𝓞 K28Cubic.K))⁰ :=
  mem_nonZeroDivisors_of_ne_zero
    (Ideal.ne_bot_of_mem_primesOver (by
      have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      simpa using hp) d.P2.2)

/-- The multiplicative class relation. -/
theorem classGroupMk_mul : d.v0.classGroupMk * d.v1.classGroupMk * d.v2.classGroupMk = 1 := by
  change ClassGroup.mk0 ⟨d.P0.1, d.P0_nonzero⟩ *
    ClassGroup.mk0 ⟨d.P1.1, d.P1_nonzero⟩ * ClassGroup.mk0 ⟨d.P2.1, d.P2_nonzero⟩ = 1
  rw [← map_mul, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (d.P0.1 * d.P1.1 * d.P2.1).IsPrincipal
  rw [← d.scalar_factorization]
  exact ⟨p, rfl⟩

/-- The additive form used by the ordinary presentation. -/
theorem class_relation :
    (1 : ℤ) • Additive.ofMul d.v0.classGroupMk +
      (1 : ℤ) • Additive.ofMul d.v1.classGroupMk +
        (1 : ℤ) • Additive.ofMul d.v2.classGroupMk = 0 := by
  simp only [one_zsmul]
  change Additive.ofMul (d.v0.classGroupMk * d.v1.classGroupMk * d.v2.classGroupMk) =
    Additive.ofMul 1
  rw [d.classGroupMk_mul]

end SplitData
end
end Elkies28.K28ScalarFibre

#print sig Elkies28.K28ScalarFibre.SplitData.scalar_factorization
#print sig Elkies28.K28ScalarFibre.SplitData.class_relation
#print axioms Elkies28.K28ScalarFibre.SplitData.scalar_factorization
#print axioms Elkies28.K28ScalarFibre.SplitData.class_relation
