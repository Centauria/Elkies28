import K28TwoLocalScan

namespace Elkies28.K28TwoLocal
open Elkies28.PackedCSR

/-- Cast any accumulated signed dot product and its Boolean parity accumulator to F2.
The two accumulators stay in lockstep under either fold. -/
lemma cast_foldl_dot (es : List Entry) (bits : Nat) (z : ℤ) (b : Bool)
    (hz : (z : ZMod 2) = cond b 1 0) :
    ((es.foldl (fun z e => z + signed e.2 *
      (cond (bits.testBit e.1) (1 : ℤ) 0)) z : ℤ) : ZMod 2) =
    cond (es.foldl (fun b e =>
      b ^^ ((odd e.2) && (bits.testBit e.1))) b) 1 0 := by
  induction es generalizing z b with
  | nil => simpa using hz
  | cons e es ih =>
      simp only [List.foldl_cons]
      apply ih
      rw [Int.cast_add, Int.cast_mul]
      have hs : (signed e.2 : ZMod 2) = if odd e.2 then 1 else 0 :=
        PackedCSR.cast_signed e.2
      rw [hs]
      cases hb : b <;> cases ho : odd e.2 <;> cases ht : bits.testBit e.1 <;>
        simp [hz, hb, ho, ht] <;> decide

/-- The efficient Boolean parity fold computes exactly the signed raw dot product mod two. -/
theorem cast_rawDot (code bits : Nat) :
    (rawDot code bits : ZMod 2) = cond (rawOdd code bits) 1 0 := by
  unfold rawDot rawOdd
  apply cast_foldl_dot
  rfl

lemma even_rawDot_of_rawOdd_eq_false {code bits : Nat}
    (h : rawOdd code bits = false) : Even (rawDot code bits) := by
  apply ZMod.intCast_eq_zero_iff_even.mp
  rw [cast_rawDot, h]
  rfl

lemma rawDot_eq_two_mul_rawHalfDot {code bits : Nat}
    (h : rawOdd code bits = false) :
    rawDot code bits = 2 * rawHalfDot code bits := by
  have he := even_rawDot_of_rawOdd_eq_false h
  unfold rawHalfDot
  obtain ⟨z, hz⟩ := he
  omega

#print sig cast_rawDot
#print sig even_rawDot_of_rawOdd_eq_false
#print sig rawDot_eq_two_mul_rawHalfDot
#print axioms cast_rawDot
#print axioms even_rawDot_of_rawOdd_eq_false
#print axioms rawDot_eq_two_mul_rawHalfDot

end Elkies28.K28TwoLocal
