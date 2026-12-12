import K28EtaGenerator
import K28ModularFieldEmbedding
import K28Audit.AxiomCheck

/-!
# Integral triples for K28

Compute with the coefficients of `1, θ, η` over `ℤ`, then interpret identities
in the ring of integers or reduce them at a checked degree-one prime. No
assertion about the index of the span of these three elements is needed.
-/

open NumberField
open K28Cubic (K c1 c3 c4 k)

namespace Elkies28.K28IntegralTriple

open K28PrimeThree (theta root_cubic)
open K28EtaGenerator (eta xiD)

abbrev T := ℤ × ℤ × ℤ

/-- The coefficient of `θ` in `θη`. -/
private def v : ℤ := (-c3 - 1) / 3

/-- The constant terms in `θη` and `η²`, respectively. -/
private def u : ℤ := c1 * c4 + k * v
private def w : ℤ := (2 * v + 1) * v - 2 * k * c4

/-- Multiplication using the reductions of `θ²`, `θη` and `η²`. -/
def mul (x y : T) : T :=
  let tt := x.2.1 * y.2.1
  let te := x.2.1 * y.2.2 + x.2.2 * y.2.1
  let ee := x.2.2 * y.2.2
  (x.1 * y.1 + 2 * xiD * tt + u * te + w * ee,
   x.1 * y.2.1 + x.2.1 * y.1 + k * tt + v * te + c4 * ee,
   x.1 * y.2.2 + x.2.2 * y.1 + c1 * tt - k * te - (v + 1) * ee)

def add (x y : T) : T := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

noncomputable def eval (x : T) : 𝓞 K :=
  (x.1 : 𝓞 K) + (x.2.1 : 𝓞 K) * theta + (x.2.2 : 𝓞 K) * eta

private theorem c1_mul_eta : (c1 : 𝓞 K) * eta =
    theta ^ 2 - (k : 𝓞 K) * theta - 2 * (xiD : 𝓞 K) := by
  apply IsFractionRing.injective (R := 𝓞 K) (K := K)
  simp only [map_mul, map_intCast, map_sub, map_pow, map_ofNat]
  change (c1 : K) * K28EtaGenerator.xi = _
  rw [K28EtaGenerator.xi, mul_div_cancel₀ _ (show (c1 : K) ≠ 0 from Int.cast_ne_zero.mpr (by decide))]
  rfl

private theorem theta_mul_eta : theta * eta = (u : 𝓞 K) + (v : 𝓞 K) * theta - (k : 𝓞 K) * eta := by
  have h : theta ^ 3 + (K28Cubic.cubA : 𝓞 K) * theta + (K28Cubic.cubC : 𝓞 K) = 0 := by
    apply IsFractionRing.injective (R := 𝓞 K) (K := K)
    simp only [map_add, map_pow, map_mul, map_intCast, map_zero]
    exact root_cubic
  rw [show K28Cubic.cubA = -2 * xiD - k ^ 2 - c1 * v by decide,
      show K28Cubic.cubC = -2 * k * xiD - c1 * u by decide] at h
  push_cast at h
  apply mul_left_cancel₀ (show (c1 : 𝓞 K) ≠ 0 from Int.cast_ne_zero.mpr (by decide))
  linear_combination (theta + (k : 𝓞 K)) * c1_mul_eta + h

private theorem eta_sq : eta ^ 2 = (w : 𝓞 K) + (c4 : 𝓞 K) * theta - ((v : 𝓞 K) + 1) * eta := by
  have hD := congrArg (fun z : ℤ => (z : 𝓞 K))
    (show 2 * xiD = 2 * k ^ 2 + c1 * (2 * v + 1) by decide)
  have ht := theta_mul_eta
  unfold u at ht
  unfold w
  push_cast at hD ht ⊢
  apply mul_left_cancel₀ (show (c1 : 𝓞 K) ≠ 0 from Int.cast_ne_zero.mpr (by decide))
  linear_combination (eta - (v : 𝓞 K)) * (c1_mul_eta - hD) + (theta - 2 * (k : 𝓞 K)) * ht

theorem eval_mul (x y : T) : eval (mul x y) = eval x * eval y := by
  dsimp only [eval, mul]
  push_cast
  linear_combination
    ((x.2.1 : 𝓞 K) * y.2.1) * c1_mul_eta -
    ((x.2.1 : 𝓞 K) * y.2.2 + (x.2.2 : 𝓞 K) * y.2.1) * theta_mul_eta -
    ((x.2.2 : 𝓞 K) * y.2.2) * eta_sq

theorem eval_add (x y : T) : eval (add x y) = eval x + eval y := by
  simp only [eval, add, Int.cast_add]
  ring

theorem eval_one : eval (1, 0, 0) = 1 := by simp [eval]

theorem eval_sq (x : T) : eval x ^ 2 = eval (mul x x) := by rw [pow_two, eval_mul]

/-- A checked triple product rewrites the corresponding product of integers. -/
theorem eval_mul_lb (x y z : T) (h : mul x y = z) : eval x * eval y = eval z := by
  rw [← eval_mul, h]

theorem eval_add_lb (x y z : T) (h : add x y = z) : eval x + eval y = eval z := by
  rw [← eval_add, h]

theorem eval_one_lb (x : T) (h : x = (1, 0, 0)) : eval x = 1 := by rw [h, eval_one]

theorem algebraMap_eval_mul_lb (x y z : T) (h : mul x y = z) :
    algebraMap (𝓞 K) K (eval x) * algebraMap (𝓞 K) K (eval y) =
      algebraMap (𝓞 K) K (eval z) := by rw [← map_mul, eval_mul_lb x y z h]

theorem algebraMap_eval_add_lb (x y z : T) (h : add x y = z) :
    algebraMap (𝓞 K) K (eval x) + algebraMap (𝓞 K) K (eval y) =
      algebraMap (𝓞 K) K (eval z) := by rw [← map_add, eval_add_lb x y z h]

/-- Evaluate at a signed translated root `t` and a proposed residue `s` of `η`. -/
def residue (p : ℕ) (t : ℤ) (s : ℕ) (x : T) : ZMod p :=
  (x.1 : ZMod p) + (x.2.1 : ZMod p) * (t : ZMod p) + (x.2.2 : ZMod p) * (s : ZMod p)

theorem residueMap_eval (d : K28RootDatum.Datum) (s : ℕ)
    (hs : (c1 : ZMod d.rationalPrime) * (s : ZMod d.rationalPrime) =
      (d.translatedRoot : ZMod d.rationalPrime) ^ 2 -
      (k : ZMod d.rationalPrime) * (d.translatedRoot : ZMod d.rationalPrime) -
      2 * (xiD : ZMod d.rationalPrime)) (x : T) :
    d.residueMap (eval x) = residue d.rationalPrime d.translatedRoot s x := by
  let : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  have h := congrArg d.residueMap c1_mul_eta
  simp only [map_mul, map_intCast, map_sub, map_pow, map_ofNat, d.residueMap_theta] at h
  have he : d.residueMap eta = (s : ZMod d.rationalPrime) :=
    mul_left_cancel₀ d.leading (h.trans hs.symm)
  simp only [eval, residue, map_add, map_mul, map_intCast, d.residueMap_theta, he]

#print sig T
#print sig mul
#print sig add
#print sig eval
#print sig eval_mul
#print sig eval_add
#print sig eval_one
#print sig eval_sq
#print sig eval_mul_lb
#print sig eval_add_lb
#print sig eval_one_lb
#print sig algebraMap_eval_mul_lb
#print sig algebraMap_eval_add_lb
#print sig residue
#print sig residueMap_eval
#print axioms T
#print axioms mul
#print axioms add
#print axioms eval
#print axioms eval_mul
#print axioms eval_add
#print axioms eval_one
#print axioms eval_sq
#print axioms eval_mul_lb
#print axioms eval_add_lb
#print axioms eval_one_lb
#print axioms algebraMap_eval_mul_lb
#print axioms algebraMap_eval_add_lb
#print axioms residue
#print axioms residueMap_eval
assert_axioms_only T mul add eval eval_mul eval_add eval_one eval_sq eval_mul_lb eval_add_lb
  eval_one_lb algebraMap_eval_mul_lb algebraMap_eval_add_lb residue residueMap_eval

end Elkies28.K28IntegralTriple
