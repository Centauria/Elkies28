import K28NormParity

/-! Assembly lemmas for generated norm-parity certificates. Only the payload is
external: the relation input comes directly from the existing Lean lists. -/

namespace Elkies28.K28NormCert

open K28NormParity

abbrev Payload := ℕ × List Term

def attach (data : List (ℤ × ℕ)) (payloads : List Payload) : List Row :=
  data.zipWith (fun d p => ⟨d, p.1, p.2⟩) payloads

theorem attach_data (data : List (ℤ × ℕ)) (payloads : List Payload)
    (h : data.length = payloads.length) : (attach data payloads).map Row.data = data := by
  induction data generalizing payloads with
  | nil => rfl
  | cons d data ih =>
    cases payloads with
    | nil => simp at h
    | cons p payloads =>
      change d :: (attach data payloads).map Row.data = d :: data
      rw [ih payloads (Nat.succ.inj h)]

/-- Merge two sorted odd-key streams, canceling equal heads. The implementation
uses only structural `List.rec`, so it also reduces in the Lean kernel. -/
def mergeKeys : List Key → List Key → List Key :=
  List.rec id fun a as mergeAs =>
    List.rec (a :: as) fun b bs mergeBs =>
      if a = b then mergeAs bs
      else if keyLE a b then a :: mergeAs (b :: bs)
      else b :: mergeBs

private theorem weightSum_self_add (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Soundness of the merge does not rely on sortedness: the only deletions
are equal pairs, whose total weight is zero in `ZMod 2`. -/
theorem weightSum_mergeKeys (w : Key → ZMod 2) (xs ys : List Key) :
    weightSum w (mergeKeys xs ys) = weightSum w xs + weightSum w ys := by
  induction xs generalizing ys with
  | nil => simp [mergeKeys]
  | cons a as ih =>
    induction ys with
    | nil => simp [mergeKeys]
    | cons b bs ih' =>
      change weightSum w (if a = b then mergeKeys as bs else
        if keyLE a b then a :: mergeKeys as (b :: bs) else b :: mergeKeys (a :: as) bs) = _
      split
      · rename_i hab
        subst b
        rw [ih, weightSum_cons, weightSum_cons]
        rw [add_add_add_comm, weightSum_self_add, zero_add]
      · split
        · simp only [weightSum_cons, ih, add_assoc]
        · simp only [weightSum_cons, ih']
          abel

/-- One level of a balanced merge over already-sorted row-local key lists. -/
def mergePass : List (List Key) → List (List Key)
  | a :: b :: xs => mergeKeys a b :: mergePass xs
  | xs => xs

theorem weightSum_mergePass (w : Key → ZMod 2) (xs : List (List Key)) :
    weightSum w (mergePass xs).flatten = weightSum w xs.flatten := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b xs ih _ =>
    simp only [mergePass, List.flatten_cons, weightSum_append, weightSum_mergeKeys, ih, add_assoc]

def mergeStreams : ℕ → List (List Key) → List Key
  | 0, xs => xs.flatten
  | n + 1, xs => mergeStreams n (mergePass xs)

theorem weightSum_mergeStreams (w : Key → ZMod 2) (fuel : ℕ) (xs : List (List Key)) :
    weightSum w (mergeStreams fuel xs) = weightSum w xs.flatten := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ n ih => rw [mergeStreams, ih, weightSum_mergePass]

/-- The generator lists each row's keys in order; eight passes suffice for a
256-row witness chunk. The theorem remains valid for any pass count. -/
def normalizeRows (fuel : ℕ) (rows : List Row) : List Key :=
  mergeStreams fuel (rows.map fun r => oddKeys r.terms)

theorem weightSum_normalizeRows (w : Key → ZMod 2) (fuel : ℕ) (rows : List Row) :
    weightSum w (normalizeRows fuel rows) = weightSum w (rowKeys rows) := by
  rw [normalizeRows, weightSum_mergeStreams]
  rfl

/-- Proof-relevant assembly: exact input order, every arithmetic row check,
and preservation for every interpretation of the certified odd-key stream. -/
structure Checked (data : List (ℤ × ℕ)) (stream : List Key) where
  rows : List Row
  exactData : rows.map Row.data = data
  checkedRows : rows.all rowTest = true
  preserves : ∀ w : Key → ZMod 2, weightSum w stream = weightSum w (rowKeys rows)

/-- `hparity` compares only the already-certified streams, not the expanded rows. -/
def Checked.merge {ld rd : List (ℤ × ℕ)} {ls rs out : List Key}
    (l : Checked ld ls) (r : Checked rd rs) (hparity : mergeKeys ls rs = out) :
    Checked (ld ++ rd) out where
  rows := l.rows ++ r.rows
  exactData := by rw [List.map_append, l.exactData, r.exactData]
  checkedRows := by rw [List.all_append, l.checkedRows, r.checkedRows]; rfl
  preserves w := by
    rw [← hparity, weightSum_mergeKeys, l.preserves, r.preserves]
    simp only [rowKeys, List.flatMap_append, weightSum_append]

end Elkies28.K28NormCert
