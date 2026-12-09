import K28Audit.AxiomCheck
import PackedCSR
import Mathlib.Data.Nat.Bitwise

/-!
# Direct indexing into a packed K28 CSR row

In `decode 131072 32`, the header uses 17 bits and each entry uses 22 bits:
`32 = 2^5` is the base of the sign-coded field, not the word width. Direct
indexing does not construct or traverse the list of preceding entries.
-/

namespace Elkies28.PackedCSR

/-- The zero-based slot's packed word, without a bounds check. -/
def wordAt (code k : Nat) : Nat :=
  (code >>> (17 + 22 * k)) % 4194304

/-- The column and sign-coded field at the slot, without a bounds check. -/
def entryAt (code k : Nat) : Entry := unpackWord 131072 (wordAt code k)

/-- The column and signed integer at the slot, without a bounds check. -/
def signedEntryAt (code k : Nat) : Nat × ℤ :=
  let e := entryAt code k
  (e.1, signed e.2)

private theorem length_decodeWords (colBase expBase count code : Nat) :
    (decodeWords colBase expBase count code).length = count := by
  induction count generalizing code with
  | zero => rfl
  | succ count ih => simp [decodeWords, ih]

/-- The low digit of the row is exactly its decoded length. -/
theorem length_decode_k28 (code : Nat) : (decode 131072 32 code).length = code % 131072 :=
  length_decodeWords _ _ _ _

private theorem getElem?_decodeWords_eq (colBase expBase count code k : Nat) (hk : k < count) :
    (decodeWords colBase expBase count code)[k]? =
      some (unpackWord colBase ((code / wordBase colBase expBase ^ k) % wordBase colBase expBase)) := by
  induction k generalizing count code with
  | zero =>
    cases count with
    | zero => omega
    | succ count => simp [decodeWords]
  | succ k ih =>
    cases count with
    | zero => omega
    | succ count =>
      simp only [decodeWords, List.getElem?_cons_succ]
      rw [ih count (code / wordBase colBase expBase) (by omega), Nat.div_div_eq_div_mul, pow_succ']

/-- At a valid slot the direct decoder returns exactly the list entry. -/
theorem getElem?_decode_eq_entryAt (code k : Nat) (hk : k < code % 131072) :
    (decode 131072 32 code)[k]? = some (entryAt code k) := by
  unfold decode
  rw [getElem?_decodeWords_eq _ _ _ _ _ hk]
  unfold entryAt wordAt
  have hcol : 131072 = (2 : Nat) ^ 17 := by decide
  have hbase : wordBase 131072 32 = (2 : Nat) ^ 22 := by decide
  have hword : wordBase 131072 32 = 4194304 := by decide
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add, pow_mul, ← hcol, ← hbase, hword]

/-- Out-of-range slots are not decoded, even if the input has trailing data. -/
theorem getElem?_decode_eq_if (code k : Nat) :
    (decode 131072 32 code)[k]? = if k < code % 131072 then some (entryAt code k) else none := by
  split_ifs with hk
  · exact getElem?_decode_eq_entryAt code k hk
  · apply List.getElem?_eq_none
    rw [length_decode_k28]
    exact Nat.le_of_not_gt hk

/-- Every valid direct slot is a member of the actual decoded row. -/
theorem entryAt_mem_decode (code k : Nat) (hk : k < code % 131072) :
    entryAt code k ∈ decode 131072 32 code :=
  List.mem_iff_getElem?.mpr ⟨k, getElem?_decode_eq_entryAt code k hk⟩

/-- Conversely, every decoded entry is the result of a valid direct slot. -/
theorem mem_decode_iff_exists_entryAt (code : Nat) (e : Entry) :
    e ∈ decode 131072 32 code ↔ ∃ k, k < code % 131072 ∧ entryAt code k = e := by
  constructor
  · intro he
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
    rw [getElem?_decode_eq_if] at hk
    split_ifs at hk with hi
    exact ⟨k, hi, Option.some.inj hk⟩
  · rintro ⟨k, hk, rfl⟩
    exact entryAt_mem_decode code k hk

/-- In a canonical row, a valid slot with the requested column certifies the
signed integer found by the actual matrix lookup. -/
theorem lookup_eq_signed_entryAt {w code k c : Nat}
    (hrow : rowOK w 131072 32 code = true) (hk : k < code % 131072)
    (hc : c = (entryAt code k).1) :
    lookup (decode 131072 32 code) c = signed (entryAt code k).2 :=
  hc ▸ lookup_eq_signed_of_mem (rowOK_unique hrow) (entryAt_mem_decode code k hk)

/-- Canonical rows enforce the original-column bound and a nonzero magnitude
at each valid direct slot. -/
theorem entryAt_bounds_of_rowOK {w code k : Nat} (hrow : rowOK w 131072 32 code = true)
    (hk : k < code % 131072) : (entryAt code k).1 < w ∧ 2 ≤ (entryAt code k).2 := by
  simp only [rowOK, Bool.and_eq_true] at hrow
  exact of_decide_eq_true (List.all_eq_true.mp hrow.1.1.2 _ (entryAt_mem_decode code k hk))

/-- The valid slots of a canonical row enumerate exactly its nonzero columns. -/
theorem lookup_ne_zero_iff_exists_entryAt {w code c : Nat} (hrow : rowOK w 131072 32 code = true) :
    lookup (decode 131072 32 code) c ≠ 0 ↔
      ∃ k, k < code % 131072 ∧ c = (entryAt code k).1 := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply lookup_eq_zero_of_notMem
    intro hc
    obtain ⟨e, he, hcol⟩ := List.mem_map.mp hc
    obtain ⟨k, hk, heq⟩ := (mem_decode_iff_exists_entryAt code e).mp he
    exact hn ⟨k, hk, hcol.symm.trans (congrArg Prod.fst heq).symm⟩
  · rintro ⟨k, hk, hc⟩
    rw [lookup_eq_signed_entryAt hrow hk hc]
    have hf := (entryAt_bounds_of_rowOK hrow hk).2
    unfold signed
    split <;> omega

assert_axioms_only length_decode_k28 getElem?_decode_eq_entryAt getElem?_decode_eq_if entryAt_mem_decode
  mem_decode_iff_exists_entryAt lookup_eq_signed_entryAt entryAt_bounds_of_rowOK
  lookup_ne_zero_iff_exists_entryAt

end Elkies28.PackedCSR
