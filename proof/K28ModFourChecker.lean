import FlatLead
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import K28Audit.AxiomCheck

/-! Exact arithmetic and coverage for a sparse transposed mod-four product.
The column lists may be proposed by any program. The checker rejects missing
entries by a global count, after proving that each proposed list is a subset
of its true supported column and has no repetitions. -/

namespace Elkies28.K28ModFourChecker

open scoped BigOperators

/-- Bit-sliced residues: one Nat of low bits and one Nat of high bits. -/
abbrev Mask := Nat × Nat

def lane (a : Mask) (t : Nat) : ZMod 4 :=
  (if a.1.testBit t then 1 else 0) + 2 * (if a.2.testBit t then 1 else 0)

def addMask (a b : Mask) : Mask :=
  (a.1 ^^^ b.1, (a.2 ^^^ b.2) ^^^ (a.1 &&& b.1))

def smulMask (x : ℤ) (a : Mask) : Mask :=
  match x % 4 with
  | 1 => a
  | 2 => (0, a.1)
  | 3 => (a.1, a.2 ^^^ a.1)
  | _ => (0, 0)

def nonzero (a : Mask) : Bool := a.1 != 0 || a.2 != 0

@[simp] theorem lane_zero (t : Nat) : lane (0, 0) t = 0 := by simp [lane]

@[simp] theorem lane_addMask (a b : Mask) (t : Nat) :
    lane (addMask a b) t = lane a t + lane b t := by
  unfold lane addMask
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.1.testBit t <;> cases a.2.testBit t <;>
    cases b.1.testBit t <;> cases b.2.testBit t <;> decide

@[simp] theorem lane_smulMask (x : ℤ) (a : Mask) (t : Nat) :
    lane (smulMask x a) t = (x : ZMod 4) * lane a t := by
  rw [← ZMod.intCast_mod x 4]
  have h0 : 0 ≤ x % 4 := Int.emod_nonneg _ (by decide)
  have h4 : x % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  unfold smulMask
  interval_cases h : x % 4 <;> simp [lane, Nat.testBit_xor] <;>
    cases a.1.testBit t <;> cases a.2.testBit t <;> decide

private theorem lane_eq_zero_of_not_nonzero {a : Mask} (h : nonzero a = false) (t : Nat) :
    lane a t = 0 := by
  rcases a with ⟨a, b⟩
  simp [nonzero] at h
  simp [h.1, h.2]

/-- Row IDs stored little-endian, 18 bits per digit, in bounded pieces.
The count is explicit, so ID zero is never mistaken for padding. -/
def decode (code : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (code % 262144) :: decode (code >>> 18) k

/-- Read a variable-length column in a small page. Each column is headed by
its 18-bit count and followed by exactly that many row IDs at the same width. -/
def pageColumn (code : Nat) : Nat → List Nat
  | 0 => decode (code >>> 18) (code % 262144)
  | k + 1 => pageColumn (code >>> (18 * (1 + code % 262144))) k

/-- Strict order with an inclusive lower bound. -/
def ordered (start : Nat) : List Nat → Bool
  | [] => true
  | i :: is => decide (start ≤ i) && ordered (i + 1) is

private theorem of_ordered {start : Nat} {rs : List Nat} (h : ordered start rs = true) :
    (∀ i ∈ rs, start ≤ i) ∧ rs.Nodup := by
  induction rs generalizing start with
  | nil => simp
  | cons r rs ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hrs, hn⟩ := ih h.2
    refine ⟨?_, List.nodup_cons.mpr ⟨?_, hn⟩⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h.1
      · have hh := hrs i hi
        omega
    · intro hr
      have hh := hrs r hr
      omega

def colValid (m : Nat) (weights : Nat → Mask) (entry : Nat → ℤ) (rs : List Nat) : Bool :=
  ordered 0 rs && rs.all fun i => decide (i < m) && nonzero (weights i) && decide (entry i ≠ 0)

def colSum (weights : Nat → Mask) (entry : Nat → ℤ) (rs : List Nat) : Mask :=
  rs.foldl (fun a i => addMask a (smulMask (entry i) (weights i))) (0, 0)

/-- A bounded section of a column, with claimed residue and number of entries. -/
def pieceOK (start stop : Nat) (weights : Nat → Mask) (entry : Nat → ℤ)
    (rs : List Nat) (sum : Mask) (count : Nat) : Bool :=
  (ordered start rs && rs.all (fun i => decide (i < stop) && nonzero (weights i) &&
    decide (entry i ≠ 0))) && decide (colSum weights entry rs = sum) && decide (rs.length = count)

private theorem ordered_widen {rs : List Nat} {a b : Nat} (hab : a ≤ b)
    (h : ordered b rs = true) : ordered a rs = true := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨hab.trans h.1, h.2⟩

private theorem ordered_append {rs ss : List Nat} {start mid : Nat} (hsm : start ≤ mid)
    (hr : ordered start rs = true) (hs : ordered mid ss = true)
    (hb : rs.all (fun i => decide (i < mid)) = true) :
    ordered start (rs ++ ss) = true := by
  induction rs generalizing start with
  | nil => exact ordered_widen hsm hs
  | cons r rs ih =>
    simp only [ordered, List.cons_append, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr hb ⊢
    exact ⟨hr.1, ih (Nat.succ_le_of_lt hb.1) hr.2 hb.2⟩

private theorem addMask_assoc (a b c : Mask) :
    addMask (addMask a b) c = addMask a (addMask b c) := by
  apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro t <;>
    simp only [addMask, Nat.testBit_xor, Nat.testBit_and] <;>
    cases a.1.testBit t <;> cases a.2.testBit t <;>
    cases b.1.testBit t <;> cases b.2.testBit t <;>
    cases c.1.testBit t <;> cases c.2.testBit t <;> decide

@[simp] private theorem zero_addMask (a : Mask) : addMask (0, 0) a = a := by
  rcases a with ⟨a, b⟩
  simp [addMask]

@[simp] private theorem addMask_zero (a : Mask) : addMask a (0, 0) = a := by
  rcases a with ⟨a, b⟩
  simp [addMask]

private theorem colSum_append (weights : Nat → Mask) (entry : Nat → ℤ) (rs ss : List Nat) :
    colSum weights entry (rs ++ ss) = addMask (colSum weights entry rs) (colSum weights entry ss) := by
  let f := fun i => smulMask (entry i) (weights i)
  have aux (xs : List Nat) (a : Mask) :
      xs.foldl (fun b i => addMask b (f i)) a =
        addMask a (xs.foldl (fun b i => addMask b (f i)) (0, 0)) := by
    induction xs generalizing a with
    | nil => simp
    | cons i xs ih =>
      simp only [List.foldl_cons, zero_addMask]
      rw [ih (addMask a (f i)), ih (f i), addMask_assoc]
  exact (List.foldl_append ..).trans (aux ss _)

theorem addMask_colSum_cons (weights : Nat → Mask) (entry : Nat → ℤ)
    (a : Mask) (i : Nat) (rs : List Nat) :
    addMask a (colSum weights entry (i :: rs)) =
      addMask (addMask a (smulMask (entry i) (weights i))) (colSum weights entry rs) := by
  rw [show i :: rs = [i] ++ rs from rfl, colSum_append, ← addMask_assoc]
  simp [colSum]

theorem pieceOK_join {start mid stop : Nat} (hsm : start ≤ mid) (hms : mid ≤ stop)
    {weights : Nat → Mask} {entry : Nat → ℤ} {rs ss : List Nat} {a b : Mask} {k l : Nat}
    (hr : pieceOK start mid weights entry rs a k = true)
    (hs : pieceOK mid stop weights entry ss b l = true) :
    pieceOK start stop weights entry (rs ++ ss) (addMask a b) (k + l) = true := by
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq] at hr hs ⊢
  refine ⟨⟨⟨ordered_append hsm hr.1.1.1 hs.1.1.1 ?_, ?_⟩, ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr
    intro i hi
    have h := List.all_eq_true.mp hr.1.1.2 i hi
    simp only [Bool.and_eq_true] at h
    exact h.1.1
  · rw [List.all_append, hs.1.1.2, Bool.and_true]
    apply List.all_eq_true.mpr
    intro i hi
    have h := List.all_eq_true.mp hr.1.1.2 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1.trans_le hms, h.1.2⟩, h.2⟩
  · rw [colSum_append, hr.1.2, hs.1.2]
  · rw [List.length_append, hr.2, hs.2]

/-- Join two checked sparse row lists without exposing the list-map expansion
at every node of a generated certificate. -/
theorem pieceOK_join_map {start mid stop : Nat} (hsm : start ≤ mid) (hms : mid ≤ stop)
    {weights : Nat → Mask} {entry : Nat → ℤ} {f : Nat → Nat}
    {rs ss : List Nat} {a b : Mask} {k l : Nat}
    (hr : pieceOK start mid weights entry (rs.map f) a k = true)
    (hs : pieceOK mid stop weights entry (ss.map f) b l = true) :
    pieceOK start stop weights entry ((rs ++ ss).map f) (addMask a b) (k + l) = true := by
  simpa only [List.map_append] using pieceOK_join hsm hms hr hs

theorem pieceOK_sound {m : Nat} {weights : Nat → Mask} {entry : Nat → ℤ}
    {rs : List Nat} {sum : Mask} {count : Nat}
    (h : pieceOK 0 m weights entry rs sum count = true) :
    colValid m weights entry rs = true ∧ colSum weights entry rs = sum ∧ rs.length = count := by
  simp only [pieceOK, colValid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem lane_colSum_aux (weights : Nat → Mask) (entry : Nat → ℤ)
    (t : Nat) (rs : List Nat) (a : Mask) :
    lane (rs.foldl (fun a i => addMask a (smulMask (entry i) (weights i))) a) t =
      lane a t + (rs.map fun i => (entry i : ZMod 4) * lane (weights i) t).sum := by
  induction rs generalizing a with
  | nil => simp
  | cons r rs ih => rw [List.foldl_cons, ih]; simp [add_assoc]

private theorem lane_colSum (weights : Nat → Mask) (entry : Nat → ℤ) (t : Nat)
    (rs : List Nat) : lane (colSum weights entry rs) t =
    (rs.map fun i => (entry i : ZMod 4) * lane (weights i) t).sum := by
  simp [colSum, lane_colSum_aux]

/-- Only rows used by the mask and nonzero entries affect the product. -/
def colSupport (m : Nat) (weights : Nat → Mask) (entry : Nat → ℤ) : Finset Nat :=
  (Finset.range m).filter (fun i => nonzero (weights i) = true ∧ entry i ≠ 0)

def rowSupport (n : Nat) (a : Nat → Nat → ℤ) (i : Nat) : Finset Nat :=
  (Finset.range n).filter (fun j => a i j ≠ 0)

private theorem colValid_sound {m : Nat} {weights : Nat → Mask} {entry : Nat → ℤ}
    {rs : List Nat} (h : colValid m weights entry rs = true) :
    rs.Nodup ∧ rs.toFinset ⊆ colSupport m weights entry := by
  simp only [colValid, Bool.and_eq_true] at h
  refine ⟨(of_ordered h.1).2, ?_⟩
  intro i hi
  have hh := List.all_eq_true.mp h.2 i (List.mem_toFinset.mp hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh.1.1, hh.1.2, hh.2⟩

private theorem sum_support_card (m n : Nat) (weights : Nat → Mask) (a : Nat → Nat → ℤ) :
    ∑ j ∈ Finset.range n, (colSupport m weights (fun i => a i j)).card =
    ∑ i ∈ Finset.range m, if nonzero (weights i) then (rowSupport n a i).card else 0 := by
  simp only [colSupport, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : nonzero (weights i) = true <;> simp [h, rowSupport, Finset.card_filter]

/-- Exact completeness from monotonicity of cardinality in each column, plus
one exact total count. No hash or sampled columns enter this theorem. -/
theorem colSupport_eq_of_total {m n : Nat} {weights : Nat → Mask} {a : Nat → Nat → ℤ}
    {rs : Nat → List Nat}
    (hvalid : ∀ j < n, colValid m weights (fun i => a i j) (rs j) = true)
    (htotal : ∑ j ∈ Finset.range n, (rs j).length =
      ∑ i ∈ Finset.range m, if nonzero (weights i) then (rowSupport n a i).card else 0)
    (j : Fin n) : (rs j.val).toFinset = colSupport m weights (fun i => a i j.val) := by
  have hs k (hk : k ∈ Finset.range n) := colValid_sound (hvalid k (Finset.mem_range.mp hk))
  have hj := Finset.mem_range.mpr j.isLt
  apply Finset.eq_of_subset_of_card_le (hs j.val hj).2
  by_contra! h
  have hlt : (∑ k ∈ Finset.range n, ((rs k).toFinset).card) <
      ∑ k ∈ Finset.range n, (colSupport m weights (fun i => a i k)).card := by
    exact Finset.sum_lt_sum (fun k hk => Finset.card_le_card (hs k hk).2) ⟨j.val, hj, h⟩
  rw [sum_support_card] at hlt
  have he : (∑ k ∈ Finset.range n, ((rs k).toFinset).card) =
      ∑ k ∈ Finset.range n, (rs k).length := by
    apply Finset.sum_congr rfl
    intro k hk
    exact List.toFinset_card_of_nodup (hs k hk).1
  rw [he, htotal] at hlt
  exact (lt_irrefl _ hlt)

/-- A checked column sum computes the literal dot product over every row. -/
theorem colSum_eq_sum {m : Nat} {weights : Nat → Mask} {entry : Nat → ℤ}
    {rs : List Nat} (hvalid : colValid m weights entry rs = true)
    (hfull : rs.toFinset = colSupport m weights entry) (t : Nat) :
    lane (colSum weights entry rs) t = ∑ i : Fin m, (entry i.val : ZMod 4) * lane (weights i.val) t := by
  let f : Nat → ZMod 4 := fun i => (entry i : ZMod 4) * lane (weights i) t
  change lane (colSum weights entry rs) t = ∑ i : Fin m, f i.val
  rw [lane_colSum, ← List.sum_toFinset _ (colValid_sound hvalid).1, hfull,
    Fin.sum_univ_eq_sum_range f]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  have h : ¬(nonzero (weights i) = true ∧ entry i ≠ 0) := by
    intro hp
    exact hn (Finset.mem_filter.mpr ⟨hi, hp⟩)
  by_cases hw : nonzero (weights i) = true
  · have ha : entry i = 0 := by simpa [hw] using h
    simp [ha]
  · have hz := lane_eq_zero_of_not_nonzero (Bool.eq_false_of_not_eq_true hw) t
    simp [hz]

/-- A kernel-friendly range sum whose proof never evaluates a large Finset. -/
def sumRange (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => f start + sumRange f (start + 1) k

theorem sumRange_add (f : Nat → Nat) (start k l : Nat) :
    sumRange f start (k + l) = sumRange f start k + sumRange f (start + k) l := by
  induction k generalizing start with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [Nat.succ_add, sumRange, sumRange, ih]
    have ha : start + 1 + k = start + (k + 1) := by omega
    rw [ha, Nat.add_assoc]

theorem sumRange_zero (f : Nat → Nat) (k : Nat) :
    sumRange f 0 k = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange_add, ih, Finset.sum_range_succ]; simp [sumRange]

/-- Bounded scans can prove an exact count alongside validity. -/
abbrev CheckedWindow (check : Nat → Bool) (value : Nat → Nat) (start len expected : Nat) : Prop :=
  FlatLead.scan check start len = true ∧ sumRange value start len = expected

theorem checkedWindow_join {check : Nat → Bool} {value : Nat → Nat} {start p q a b : Nat}
    (left : CheckedWindow check value start p a)
    (right : CheckedWindow check value (start + p) q b) :
    CheckedWindow check value start (p + q) (a + b) :=
  ⟨FlatLead.scan_join left.1 right.1, (sumRange_add _ _ _ _).trans (congrArg₂ (· + ·) left.2 right.2)⟩

end Elkies28.K28ModFourChecker

#print sig Elkies28.K28ModFourChecker.colSupport_eq_of_total
#print sig Elkies28.K28ModFourChecker.colSum_eq_sum
#print sig Elkies28.K28ModFourChecker.pieceOK_join_map
#print axioms Elkies28.K28ModFourChecker.colSupport_eq_of_total
#print axioms Elkies28.K28ModFourChecker.colSum_eq_sum
#print axioms Elkies28.K28ModFourChecker.pieceOK_join_map
assert_axioms_only Elkies28.K28ModFourChecker.colSupport_eq_of_total
  Elkies28.K28ModFourChecker.colSum_eq_sum Elkies28.K28ModFourChecker.pieceOK_join_map
