import K28KummerWitnessData

/-! The five possible slopes in the genuine K28 support data.  The
normalization is computable without choosing representatives for the K28 field. -/

namespace Elkies28.K28SimpleTwoArithmetic

abbrev Row := ℤ × ℕ

def rowExp : ℕ → ℕ
  | 1 => 1
  | 3 => 2
  | _ => 0

def oddPart : ℕ → ℤ
  | 2 => 3
  | 4 => 5
  | _ => 1

def rowDigit : ℕ → ℕ
  | 2 => 7
  | 4 => 1
  | _ => 5

def reducedCoeff (n : ℕ) : ℤ := K28Cubic.c1 / (2 : ℤ) ^ rowExp n

/-- The identities needed for each slope, including its normalized residue
at the integral cubic root approximated by 2 modulo 8. -/
lemma row_table (n : ℕ) (hn : n ≤ 4) :
    (2 : ℤ) ^ rowExp n * reducedCoeff n = K28Cubic.c1 ∧
    (2 : ℤ) ^ rowExp n * oddPart n = (n : ℤ) + 1 ∧
    (8 : ℤ) ∣ reducedCoeff n ∧
    (8 : ℤ) ∣ -oddPart n * (K28Cubic.k + 2) - (rowDigit n : ℤ) := by
  interval_cases n <;> decide

structure Summary where
  valid : Bool
  exponent : ℕ
  residue : ZMod 8
  deriving DecidableEq

def summarize (rows : List Row) : Summary where
  valid := rows.all (fun p => decide (p.2 ≤ 4))
  exponent := (rows.map (fun p => rowExp p.2)).sum
  residue := (rows.map (fun p => (rowDigit p.2 : ZMod 8))).prod

def zeroSummary : Summary := ⟨true, 0, 1⟩

def joinSummary (a b : Summary) : Summary :=
  ⟨a.valid && b.valid, a.exponent + b.exponent, a.residue * b.residue⟩

lemma summarize_exponent (rows : List Row) :
    (rows.map (fun p => rowExp p.2)).sum = (summarize rows).exponent := rfl

def summarizeChunks (chunks : List (List Row)) : Summary :=
  (chunks.map summarize).foldr joinSummary zeroSummary

lemma summarize_append (xs ys : List Row) :
    summarize (xs ++ ys) = joinSummary (summarize xs) (summarize ys) := by
  simp only [summarize, joinSummary, List.all_append, List.map_append,
    List.sum_append, List.prod_append]

lemma summarize_flatten (chunks : List (List Row)) :
    summarize chunks.flatten = summarizeChunks chunks := by
  induction chunks with
  | nil => rfl
  | cons xs chunks ih =>
    simp only [List.flatten_cons, summarize_append, ih, summarizeChunks,
      List.map_cons, List.foldr_cons]

lemma summarize_valid {rows : List Row} (h : (summarize rows).valid = true) :
    ∀ p ∈ rows, p.2 ≤ 4 := by
  simpa only [summarize, List.all_eq_true, decide_eq_true_eq] using h

end Elkies28.K28SimpleTwoArithmetic
