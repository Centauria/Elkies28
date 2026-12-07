import K28KummerWitnessData

/-! Computable residue arithmetic for O/P at the actual primes. The congruence
proofs linking this arithmetic to the maximal order are in `P7SolResidue`. -/

namespace Elkies28.SevenLocalSquares
open K28KummerWitnessData

/-- Linear residue, constant quadratic coefficient, linear quadratic coefficient. -/
structure Digits where
  one : ℕ
  two0 : ℕ
  two1 : ℕ
  deriving DecidableEq, Repr

def Digits.unit : Digits := ⟨1,1,0⟩

def Digits.mul (x y : Digits) : Digits :=
  ⟨(x.one*y.one)%7,
    (x.two0*y.two0 + 6*x.two1*y.two1)%7,
    (x.two0*y.two1 + x.two1*y.two0 + 3*x.two1*y.two1)%7⟩

def rowDigits (x : ℤ × ℕ) : Digits :=
  let b := (x.2+1)%7
  ⟨b,(-3*x.1 % 7).toNat,3*b%7⟩

def dataDigits (xs : List (ℤ × ℕ)) : Digits :=
  xs.foldl (fun e x => e.mul (rowDigits x)) Digits.unit

def chunksDigits (xss : List (List (ℤ × ℕ))) : Digits :=
  xss.foldl (fun e xs => e.mul (dataDigits xs)) Digits.unit

end Elkies28.SevenLocalSquares
