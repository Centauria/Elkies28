import K28RawSegmentCommon

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28CompactRoot

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

/-- A root of the translated cubic modulo a conductor-coprime prime determines
an actual degree-one maximal-order prime.  No factorization of the quadratic
complement is needed. -/
theorem linear_mem_monicFactorsMod (p : ℕ) [Fact p.Prime] (t : ZMod p)
    (ht : hEval p t = 0) :
    (X - C t) ∈ RingOfIntegers.monicFactorsMod theta p := by
  rw [RingOfIntegers.mem_monicFactorsMod_iff]
  refine ⟨irreducible_X_sub_C _, monic_X_sub_C _, ?_⟩
  rw [minpoly_theta, dvd_iff_isRoot]
  simpa [K28Cubic.h, hEval, IsRoot, eval_add, eval_mul, eval_pow] using ht

/-- The prime-over-`p` package determined by a translated root. -/
noncomputable def primeOverOfRoot (p : ℕ) [Fact p.Prime] (t : ZMod p)
    (hp : ¬ p ∣ RingOfIntegers.exponent theta) (ht : hEval p t = 0) :
    (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
    ⟨X - C t, linear_mem_monicFactorsMod p t ht⟩

/-- The actual ordinary prime associated to a translated root. -/
noncomputable def primeOfRoot (p : ℕ) [Fact p.Prime] (t : ZMod p)
    (hp : ¬ p ∣ RingOfIntegers.exponent theta) (ht : hEval p t = 0) :
    HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := (primeOverOfRoot p t hp ht).1
  isPrime := (primeOverOfRoot p t hp ht).2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by have hp0 : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero; simp [hp0])
    (primeOverOfRoot p t hp ht).2

@[simp] theorem primeOfRoot_mem_primesOver (p : ℕ) [Fact p.Prime] (t : ZMod p)
    (hp : ¬ p ∣ RingOfIntegers.exponent theta) (ht : hEval p t = 0) :
    (primeOfRoot p t hp ht).asIdeal ∈
      (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (primeOverOfRoot p t hp ht).2

@[simp] theorem primeOfRoot_inertiaDeg (p : ℕ) [Fact p.Prime] (t : ZMod p)
    (hp : ¬ p ∣ RingOfIntegers.exponent theta) (ht : hEval p t = 0) :
    (primeOfRoot p t hp ht).asIdeal.inertiaDeg ℤ = 1 := by
  change ((primeOverOfRoot p t hp ht).1).inertiaDeg ℤ = 1
  dsimp only [primeOverOfRoot]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    hp (linear_mem_monicFactorsMod p t ht), natDegree_X_sub_C]

@[simp] theorem primeOfRoot_absNorm (p : ℕ) [Fact p.Prime] (t : ZMod p)
    (hp : ¬ p ∣ RingOfIntegers.exponent theta) (ht : hEval p t = 0) :
    (primeOfRoot p t hp ht).asIdeal.absNorm = p := by
  letI : (primeOfRoot p t hp ht).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (primeOverOfRoot p t hp ht).2.2
  have h := Ideal.pow_inertiaDeg p (primeOfRoot p t hp ht).asIdeal
  rw [primeOfRoot_inertiaDeg p t hp ht, pow_one] at h
  exact h.symm

/-- A checked raw-root certificate.  The proofs are arithmetic inputs to the
constructor, not assumptions about class generation or relation exactness. -/
structure RootCert where
  original : Fin 92945
  p : ℕ
  hp : p.Prime
  r : ZMod p
  t : ZMod p
  hrt : -((K28Cubic.c1 : ZMod p) * r + (K28Cubic.k : ZMod p)) = t
  hc1 : (K28Cubic.c1 : ZMod p) ≠ 0
  hpExp : ¬ p ∣ RingOfIntegers.exponent theta
  ht : hEval p t = 0

/-- The genuine maximal-order prime produced by a checked root certificate. -/
noncomputable def primeOfCert (c : RootCert) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  letI : Fact c.p.Prime := ⟨c.hp⟩
  primeOfRoot c.p c.t c.hpExp c.ht

@[simp] theorem primeOfCert_mem_primesOver (c : RootCert) :
    (primeOfCert c).asIdeal ∈
      (Ideal.span {(c.p : ℤ)}).primesOver (𝓞 K28Cubic.K) := by
  letI : Fact c.p.Prime := ⟨c.hp⟩
  exact primeOfRoot_mem_primesOver c.p c.t c.hpExp c.ht

@[simp] theorem primeOfCert_inertiaDeg (c : RootCert) :
    (primeOfCert c).asIdeal.inertiaDeg ℤ = 1 := by
  letI : Fact c.p.Prime := ⟨c.hp⟩
  exact primeOfRoot_inertiaDeg c.p c.t c.hpExp c.ht

@[simp] theorem primeOfCert_absNorm (c : RootCert) :
    (primeOfCert c).asIdeal.absNorm = c.p := by
  letI : Fact c.p.Prime := ⟨c.hp⟩
  exact primeOfRoot_absNorm c.p c.t c.hpExp c.ht

/-- The certified entry really is a root of the original nonmonic raw model. -/
theorem cert_rawRoot (c : RootCert) : rawEval c.p c.r = 0 := by
  letI : Fact c.p.Prime := ⟨c.hp⟩
  exact rawRoot_is_root c.p c.r c.t c.hrt c.ht c.hc1

/-- Zero-based raw-root position to original `Columns.txt` position.
The two jumps skip the fifteen initial special columns and the two special
columns 4899 and 4900. -/
def rawOriginalAt (i : ℕ) : ℕ := if i < 4884 then i + 15 else i + 17

lemma rawOriginalAt_lt {i : ℕ} (hi : i < 92928) : rawOriginalAt i < 92945 := by
  unfold rawOriginalAt
  split_ifs <;> omega

lemma rawOriginalAt_strictMono : StrictMono rawOriginalAt := by
  intro i j hij
  unfold rawOriginalAt
  split_ifs <;> omega

/-- The original `Fin 92945` index of a raw-root position. -/
def rawOriginalFin (i : Fin 92928) : Fin 92945 :=
  ⟨rawOriginalAt i.val, rawOriginalAt_lt i.isLt⟩

/-- A certificate block has the exact literal original-column indexing. -/
def CertSeq (base : ℕ) {n : ℕ} (f : Fin n → RootCert) : Prop :=
  ∀ i, (f i).original.val = rawOriginalAt (base + i.val)

/-- Resize a certificate block without changing any index. -/
def certResize {m n : ℕ} (h : m = n) (f : Fin m → RootCert) : Fin n → RootCert :=
  fun i => f (finCongr h.symm i)

theorem CertSeq.resize {base m n : ℕ} (h : m = n) (f : Fin m → RootCert)
    (hf : CertSeq base f) : CertSeq base (certResize h f) := by
  intro i
  exact hf (finCongr h.symm i)

theorem CertSeq.append {base m n : ℕ} (f : Fin m → RootCert) (g : Fin n → RootCert)
    (hf : CertSeq base f) (hg : CertSeq (base + m) g) :
    CertSeq base (Fin.append f g) := by
  intro i
  refine Fin.addCases (m := m) (n := n) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact hf j
  · rw [Fin.append_right]
    simpa only [Fin.coe_natAdd, Nat.add_assoc] using hg j

/-- The class in the genuine ordinary ideal class group. -/
noncomputable def classOfRoot (p : ℕ) [Fact p.Prime] (t : ZMod p)
    (hp : ¬ p ∣ RingOfIntegers.exponent theta) (ht : hEval p t = 0) :
    Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  Additive.ofMul (primeOfRoot p t hp ht).classGroupMk

#print axioms Elkies28.K28CompactRoot.linear_mem_monicFactorsMod
#print axioms Elkies28.K28CompactRoot.primeOfRoot_inertiaDeg
#print axioms Elkies28.K28CompactRoot.primeOfRoot_absNorm
#print axioms Elkies28.K28CompactRoot.primeOfCert_mem_primesOver
#print axioms Elkies28.K28CompactRoot.primeOfCert_inertiaDeg
#print axioms Elkies28.K28CompactRoot.primeOfCert_absNorm
#print axioms Elkies28.K28CompactRoot.cert_rawRoot
#print axioms Elkies28.K28CompactRoot.CertSeq.append
#print axioms Elkies28.K28CompactRoot.rawOriginalAt_strictMono

end
end Elkies28.K28CompactRoot
