import K28NormCertCore

/-! Compact data and range-partitioned parity-tree assembly. Fixed-width
packing is only an encoding: checks are stated about the decoded rows/keys. -/

namespace Elkies28.K28NormCert

open K28NormParity

private def keyBase : ℕ := 2097152 -- 2^21
private def expBase : ℕ := 8
private def codeBase : ℕ := keyBase * keyBase

/-- Low digit first, in a structurally computed bounded-size block. -/
def unpackDigits (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, word => (word % base) :: unpackDigits base n (word / base)

def unpackKey (code : ℕ) : Key := (code / keyBase, code % keyBase)

def packedRow (small count word : ℕ) : Payload :=
  (small, (unpackDigits (codeBase * expBase) count word).map fun n =>
    (unpackKey (n / expBase), n % expBase))

def packedStream (blocks : List (ℕ × ℕ)) : List Key :=
  blocks.flatMap fun b => (unpackDigits codeBase b.1 b.2).map unpackKey

/-- Partition boundaries are chosen externally to cap computation, but are not
needed in the weight theorem. A same-partition merge only deletes equal keys. -/
def mergeBlocks : List (List Key) → List (List Key) → List (List Key)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => mergeKeys x y :: mergeBlocks xs ys

theorem weightSum_mergeBlocks (w : Key → ZMod 2) (xs ys : List (List Key)) :
    weightSum w (mergeBlocks xs ys).flatten = weightSum w xs.flatten + weightSum w ys.flatten := by
  induction xs generalizing ys with
  | nil => simp [mergeBlocks]
  | cons x xs ih =>
    cases ys with
    | nil => simp [mergeBlocks]
    | cons y ys =>
      simp only [mergeBlocks, List.flatten_cons, weightSum_append, weightSum_mergeKeys, ih]
      abel

/-- Combine two certificates without evaluating any of their rows. The two
lists of exact witnesses stay chunked all the way to the root. -/
def Checked.mergePartitioned {ld rd : List (List (ℤ × ℕ))} {ls rs out : List (List Key)}
    (l : Checked ld.flatten ls.flatten) (r : Checked rd.flatten rs.flatten)
    (hparity : mergeBlocks ls rs = out) : Checked (ld ++ rd).flatten out.flatten where
  rows := l.rows ++ r.rows
  exactData := by rw [List.map_append, l.exactData, r.exactData, List.flatten_append]
  checkedRows := by rw [List.all_append, l.checkedRows, r.checkedRows]; rfl
  preserves w := by
    rw [← hparity, weightSum_mergeBlocks, l.preserves, r.preserves]
    simp only [rowKeys, List.flatMap_append, weightSum_append]

end Elkies28.K28NormCert
