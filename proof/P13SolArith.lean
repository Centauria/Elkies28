import K28KummerWitnessData

/-! Computational residue operations. The maximal-order interpretation is proved
separately in `P13SolBridge`: η² = −5η−5 in the true degree-two residue field. -/

namespace Elkies28.ThirteenLocalSquares

/-- A pair is the constant and linear coefficient in the genuine eta coordinate. -/
def mulQ (x y : ℤ × ℤ) : ℤ × ℤ :=
  ((x.1*y.1 - 5*x.2*y.2) % 13, (x.1*y.2 + x.2*y.1 - 5*x.2*y.2) % 13)

structure Stats where
  size : ℕ
  one : ℤ
  two : ℤ × ℤ
  deriving DecidableEq

def Stats.unit : Stats := ⟨0, 1, (1, 0)⟩

def Stats.mul (x y : Stats) : Stats :=
  ⟨x.size+y.size, (x.one*y.one) % 13, mulQ x.two y.two⟩

def rowStats (x : ℤ × ℕ) : Stats :=
  let b : ℤ := (x.2 : ℤ) + 1
  ⟨1, 3*b, (8*x.1 + 2*b, 6*b)⟩

def chunkStats : List (ℤ × ℕ) → Stats
  | [] => Stats.unit
  | x :: xs => (rowStats x).mul (chunkStats xs)

def chunksStats : List (List (ℤ × ℕ)) → Stats
  | [] => Stats.unit
  | xs :: xss => (chunkStats xs).mul (chunksStats xss)

@[simp] theorem chunkStats_size (xs : List (ℤ × ℕ)) : (chunkStats xs).size = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [chunkStats, Stats.mul, rowStats, ih, Nat.add_comm]

@[simp] theorem chunksStats_size (xss : List (List (ℤ × ℕ))) :
    (chunksStats xss).size = xss.flatten.length := by
  induction xss with
  | nil => rfl
  | cons xs xss ih => simp [chunksStats, Stats.mul, List.flatten_cons, ih]

end Elkies28.ThirteenLocalSquares
