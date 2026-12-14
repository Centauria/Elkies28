import RouteE.PrimeIdealRootBridge
import RouteE.RetainedPrefix
import RouteE.TreeMembership
import RouteE.FiniteFieldCoverage

/-!
# Route E3 end-to-end coverage pilots

These four examples exercise the genuine maximal-order bridge, raw-tree
membership, the retained-prefix identity, and the three finite-field coverage
cases.  All numerical witnesses are checked by the kernel.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.RouteE

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28CompactRoot Elkies28.K28Column
open Elkies28.K28OrdinaryPresentation Elkies28.K28RootDatum

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

/-- Euler's criterion directly for the discriminant of the quadratic
complement after one root has been removed. -/
theorem root_unique_of_qdisc_euler {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A C : ℤ} {r : ZMod p}
    (hr : hEval p A C r = 0)
    (hdisc : (-3 * r ^ 2 - 4 * (A : ZMod p)) ^ (p / 2) = -1)
    {x : ZMod p} (hx : hEval p A C x = 0) : x = r := by
  have hnot : ¬ IsSquare (-3 * r ^ 2 - 4 * (A : ZMod p)) :=
    not_isSquare_of_pow_half_eq_neg_one hp2 hdisc
  have key : (x - r) * (x ^ 2 + x * r + r ^ 2 + (A : ZMod p)) = 0 := by
    simp only [hEval] at hx hr
    linear_combination hx - hr
  rcases mul_eq_zero.1 key with hxr | hq
  · exact sub_eq_zero.1 hxr
  · exfalso
    apply hnot
    refine ⟨2 * x + r, ?_⟩
    have hsq : (2 * x + r) ^ 2 = -3 * r ^ 2 - 4 * (A : ZMod p) := by
      linear_combination 4 * hq
    linear_combination -hsq

/-- Reify a logarithmic-cost natural modular-power computation as an Euler
witness. -/
theorem euler_of_powMod {p : ℕ} [Fact p.Prime] (d : ℕ)
    (h : powMod p d (p / 2) = p - 1) : (d : ZMod p) ^ (p / 2) = -1 := by
  rw [← powMod_cast, h, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one,
    ZMod.natCast_self, zero_sub]

section TwentyThree

local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- The zero-root case.  `(11,19,21)` is the inverse U; the reduced
Frobenius remainder `X^23 mod h` is `(6,9,9)` and is recomputed by `pow3`. -/
theorem no_root_twentyThree {r : ZMod 23}
    (hr : hEval_Raw 23 r = 0) : False := by
  apply no_root_of_frobenius (p := 23) (a := K28Cubic.cubA) (c := K28Cubic.cubC)
    (A := 22) (C := 11) (S := (11, 19, 21))
    (by decide) (by decide) (by unfold frobCert; decide +kernel)
  exact hr

end TwentyThree

section TwentyNine

open Elkies28.K28R000

local instance : Fact (Nat.Prime 29) := ⟨prime_29⟩

theorem root_twentyNine : hEval_Raw 29 (9 : ZMod 29) = 0 := by decide

theorem qdisc_twentyNine_euler :
    (-3 * (9 : ZMod 29) ^ 2 - 4 * (K28Cubic.cubA : ZMod 29)) ^ (29 / 2) = -1 := by
  have hq : (-3 * (9 : ZMod 29) ^ 2 - 4 * (K28Cubic.cubA : ZMod 29)) =
      (10 : ZMod 29) := by decide
  rw [hq]
  exact euler_of_powMod 10 (by decide +kernel)

/-- The genuine degree-one maximal-order prime selected by the p=29 Datum. -/
noncomputable def primeTwentyNine : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 29 (9 : ZMod 29) datum000.exponent root_twentyNine

/-- The raw/retained coordinate 15 denotes exactly that prime's class. -/
theorem ordinaryClass_fifteen_eq_primeTwentyNine :
    ordinaryClass (15 : Fin 92638) = ordinaryClassOfPrime primeTwentyNine := by
  unfold primeTwentyNine
  exact ordinaryClass_eq_primeOfRoot_of_datum datum000 ofDatum_datum000_mem_rawData
    (15 : Fin 92945) rfl (15 : Fin 92638)
    (keep_eq_self (by omega) (keepCode_eq_self_of_lt 15 (by omega)))
    (9 : ZMod 29) (by rfl) root_twentyNine

/-- Every degree-one prime above 29 is the retained Datum prime. -/
theorem eq_primeTwentyNine_of_absNorm
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (habs : v.asIdeal.absNorm = 29) :
    v = primeTwentyNine := by
  obtain ⟨t, ht, hv⟩ := exists_primeOfRoot_of_absNorm_prime v 29 datum000.exponent habs
  have htunique : t = (9 : ZMod 29) := by
    apply root_unique_of_qdisc_euler (A := K28Cubic.cubA) (C := K28Cubic.cubC)
      (r := (9 : ZMod 29)) (by norm_num) root_twentyNine qdisc_twentyNine_euler
    exact ht
  subst t
  apply HeightOneSpectrum.ext
  simpa only [primeTwentyNine] using hv

/-- End-to-end p=29 coverage at the ordinary presentation. -/
theorem ordinaryClass_fifteen_eq_of_absNorm_twentyNine
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (habs : v.asIdeal.absNorm = 29) :
    ordinaryClass (15 : Fin 92638) = ordinaryClassOfPrime v := by
  rw [eq_primeTwentyNine_of_absNorm v habs]
  exact ordinaryClass_fifteen_eq_primeTwentyNine

end TwentyNine

section FortyOne

open Elkies28.K28R000

local instance : Fact (Nat.Prime 41) := ⟨prime_41⟩

theorem root_fortyOne_thirtyTwo : hEval_Raw 41 (32 : ZMod 41) = 0 := by decide
theorem root_fortyOne_zero : hEval_Raw 41 (0 : ZMod 41) = 0 := by decide
theorem root_fortyOne_nine : hEval_Raw 41 (9 : ZMod 41) = 0 := by decide

noncomputable def primeFortyOne_thirtyTwo : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 41 (32 : ZMod 41) datum002.exponent root_fortyOne_thirtyTwo
noncomputable def primeFortyOne_zero : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 41 (0 : ZMod 41) datum003.exponent root_fortyOne_zero
noncomputable def primeFortyOne_nine : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 41 (9 : ZMod 41) datum004.exponent root_fortyOne_nine

theorem ordinaryClass_seventeen_eq_primeFortyOne :
    ordinaryClass (17 : Fin 92638) = ordinaryClassOfPrime primeFortyOne_thirtyTwo := by
  unfold primeFortyOne_thirtyTwo
  exact ordinaryClass_eq_primeOfRoot_of_datum datum002 ofDatum_datum002_mem_rawData
    (17 : Fin 92945) rfl (17 : Fin 92638)
    (keep_eq_self (by omega) (keepCode_eq_self_of_lt 17 (by omega)))
    (32 : ZMod 41) (by rfl) root_fortyOne_thirtyTwo

theorem ordinaryClass_eighteen_eq_primeFortyOne :
    ordinaryClass (18 : Fin 92638) = ordinaryClassOfPrime primeFortyOne_zero := by
  unfold primeFortyOne_zero
  exact ordinaryClass_eq_primeOfRoot_of_datum datum003 ofDatum_datum003_mem_rawData
    (18 : Fin 92945) rfl (18 : Fin 92638)
    (keep_eq_self (by omega) (keepCode_eq_self_of_lt 18 (by omega)))
    (0 : ZMod 41) (by rfl) root_fortyOne_zero

theorem ordinaryClass_nineteen_eq_primeFortyOne :
    ordinaryClass (19 : Fin 92638) = ordinaryClassOfPrime primeFortyOne_nine := by
  unfold primeFortyOne_nine
  exact ordinaryClass_eq_primeOfRoot_of_datum datum004 ofDatum_datum004_mem_rawData
    (19 : Fin 92945) rfl (19 : Fin 92638)
    (keep_eq_self (by omega) (keepCode_eq_self_of_lt 19 (by omega)))
    (9 : ZMod 41) (by rfl) root_fortyOne_nine

/-- Three distinct roots exhaust the genuine degree-one fibre above 41. -/
theorem prime_cases_of_absNorm_fortyOne
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (habs : v.asIdeal.absNorm = 41) :
    v = primeFortyOne_thirtyTwo ∨ v = primeFortyOne_zero ∨ v = primeFortyOne_nine := by
  obtain ⟨t, ht, hv⟩ := exists_primeOfRoot_of_absNorm_prime v 41 datum002.exponent habs
  have hc : t = (32 : ZMod 41) ∨ t = (0 : ZMod 41) ∨ t = (9 : ZMod 41) := by
    apply mem_threeRoots_of_roots (A := K28Cubic.cubA) (C := K28Cubic.cubC)
      (by decide) (by decide) (by decide)
      root_fortyOne_thirtyTwo root_fortyOne_zero root_fortyOne_nine
    exact ht
  rcases hc with rfl | rfl | rfl
  · left
    apply HeightOneSpectrum.ext
    simpa only [primeFortyOne_thirtyTwo] using hv
  · right; left
    apply HeightOneSpectrum.ext
    simpa only [primeFortyOne_zero] using hv
  · right; right
    apply HeightOneSpectrum.ext
    simpa only [primeFortyOne_nine] using hv

/-- End-to-end split-prime coverage at the ordinary presentation. -/
theorem ordinaryClass_cover_of_absNorm_fortyOne
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (habs : v.asIdeal.absNorm = 41) :
    ordinaryClass (17 : Fin 92638) = ordinaryClassOfPrime v ∨
      ordinaryClass (18 : Fin 92638) = ordinaryClassOfPrime v ∨
      ordinaryClass (19 : Fin 92638) = ordinaryClassOfPrime v := by
  rcases prime_cases_of_absNorm_fortyOne v habs with hv | hv | hv
  · left
    rw [hv]
    exact ordinaryClass_seventeen_eq_primeFortyOne
  · right; left
    rw [hv]
    exact ordinaryClass_eighteen_eq_primeFortyOne
  · right; right
    rw [hv]
    exact ordinaryClass_nineteen_eq_primeFortyOne

end FortyOne

section NineteenThousandSixHundredEightyOne

open Elkies28.K28R011

local instance : Fact (Nat.Prime 19681) := ⟨prime_19681⟩

theorem root_19681 : hEval_Raw 19681 (8883 : ZMod 19681) = 0 := by decide

theorem qdisc_19681_euler :
    (-3 * (8883 : ZMod 19681) ^ 2 - 4 * (K28Cubic.cubA : ZMod 19681)) ^
      (19681 / 2) = -1 := by
  have hq : (-3 * (8883 : ZMod 19681) ^ 2 -
      4 * (K28Cubic.cubA : ZMod 19681)) = (2202 : ZMod 19681) := by decide
  rw [hq]
  exact euler_of_powMod 2202 (by decide +kernel)

noncomputable def prime19681 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 19681 (8883 : ZMod 19681) datum024.exponent root_19681

theorem ordinaryClass_2239_eq_prime19681 :
    ordinaryClass (2239 : Fin 92638) = ordinaryClassOfPrime prime19681 := by
  unfold prime19681
  exact ordinaryClass_eq_primeOfRoot_of_datum datum024
    ofDatum_K28R011_datum024_mem_rawData (2239 : Fin 92945) rfl (2239 : Fin 92638)
    (keep_eq_self (by omega) (keepCode_eq_self_of_lt 2239 (by omega)))
    (8883 : ZMod 19681) (by rfl) root_19681

theorem eq_prime19681_of_absNorm
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (habs : v.asIdeal.absNorm = 19681) :
    v = prime19681 := by
  obtain ⟨t, ht, hv⟩ := exists_primeOfRoot_of_absNorm_prime v 19681 datum024.exponent habs
  have htunique : t = (8883 : ZMod 19681) := by
    apply root_unique_of_qdisc_euler (A := K28Cubic.cubA) (C := K28Cubic.cubC)
      (r := (8883 : ZMod 19681)) (by norm_num) root_19681 qdisc_19681_euler
    exact ht
  subst t
  apply HeightOneSpectrum.ext
  simpa only [prime19681] using hv

/-- A larger one-root pilot, including nontrivial leaf 011 and scalar
exponent 9840, all the way to raw/retained class coordinate 2239. -/
theorem ordinaryClass_2239_eq_of_absNorm_19681
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (habs : v.asIdeal.absNorm = 19681) :
    ordinaryClass (2239 : Fin 92638) = ordinaryClassOfPrime v := by
  rw [eq_prime19681_of_absNorm v habs]
  exact ordinaryClass_2239_eq_prime19681

end NineteenThousandSixHundredEightyOne

#print sig no_root_twentyThree
#print sig ordinaryClass_fifteen_eq_of_absNorm_twentyNine
#print sig ordinaryClass_cover_of_absNorm_fortyOne
#print sig ordinaryClass_2239_eq_of_absNorm_19681

assert_axioms_only root_unique_of_qdisc_euler
assert_axioms_only no_root_twentyThree
assert_axioms_only ordinaryClass_fifteen_eq_of_absNorm_twentyNine
assert_axioms_only ordinaryClass_cover_of_absNorm_fortyOne
assert_axioms_only ordinaryClass_2239_eq_of_absNorm_19681

end
end Elkies28.RouteE
