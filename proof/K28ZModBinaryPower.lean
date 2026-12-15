import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import K28Audit.AxiomCheck

/-!
# Short certificates for powers and quadratic characters mod p

A least-significant-bit-first witness reduces a fixed finite-field power to
a logarithmic explicit sequence of squarings and multiplications.
Ordinary `decide` then
checks only those explicit multiplications, not an enumeration of the field or
an exponentially long unary exponentiation.
-/

namespace Elkies28.K28ZModBinaryPower

/-- Interpret a little-endian binary expansion. -/
def binaryValue : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * binaryValue rest

/-- Square-and-multiply along a finite, explicit little-endian exponent tape. -/
def stagedPow (p : ℕ) (a : ZMod p) : List Bool → ZMod p
  | [] => 1
  | b :: rest => let r := stagedPow p a rest; if b then a * r ^ 2 else r ^ 2

theorem stagedPow_eq (p : ℕ) (a : ZMod p) (bits : List Bool) :
    stagedPow p a bits = a ^ binaryValue bits := by
  induction bits with
  | nil => simp [stagedPow, binaryValue]
  | cons b rest ih =>
    cases b <;> simp [stagedPow, binaryValue, ih, pow_add, pow_mul', pow_two]

/-- A numerical power certificate yields the ordinary Legendre character.
The residue, expansion, powers and primes are still hypotheses to be checked;
no finite-field computation is hidden in the signature of the generic result. -/
theorem quadraticChar_eq_of_stagedPow {p : ℕ} [Fact p.Prime]
    (a r : ZMod p) (bits : List Bool) (s : ℤ) (ha : a ≠ 0)
    (hp : p % 4 = 1) (hb : binaryValue bits = p / 2)
    (hc : stagedPow p a bits = r)
    (hr : (if r = 1 then 1 else -1) = s) :
    quadraticChar (ZMod p) a = s := by
  rw [quadraticChar_apply, quadraticCharFun_eq_pow_of_char_ne_two
    (by rw [ZMod.ringChar_zmod_n]; omega) ha, ZMod.card, ← hb,
    ← stagedPow_eq, hc]
  exact hr

#print sig binaryValue
#print sig stagedPow
#print sig stagedPow_eq
#print sig quadraticChar_eq_of_stagedPow
#print axioms binaryValue
#print axioms stagedPow
#print axioms stagedPow_eq
#print axioms quadraticChar_eq_of_stagedPow
assert_axioms_only binaryValue
assert_axioms_only stagedPow
assert_axioms_only stagedPow_eq
assert_axioms_only quadraticChar_eq_of_stagedPow

end Elkies28.K28ZModBinaryPower
