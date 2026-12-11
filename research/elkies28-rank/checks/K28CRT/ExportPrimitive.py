#!/usr/bin/env python3
"""Export an exact finite-support primitive row relation for a Lean kernel.

The generator is the untrusted data-reconstruction boundary.  It replays the
specified row tape once, emits no all-rows witness and no dense integer matrix,
and records only strictly ordered sparse signed coefficient/incidence lists.
The generated checker rebinds these integers to ``FullData.A`` and proves the
finite sums and bounded selected rows by computation.  Global support, gcd, and
all-column completion are NOT claimed by the bounded kernel; tape replay alone
pins and computes the reconstruction/gcd at the untrusted generator boundary.
The `bounded` command emits literal real-data finite column checks; small
model support components are separate. Full export emits an experimental tree
representation only. Neither output is a claim that the all-92638-column
primitive theorem has already been compiled.

The reconstructed full relation was already checked by ROOT GlobalWitness.py.
This generator therefore does not redo that all-column zero check.  Its Lean
relation does a separate finite-support exact check for the emitted data.

This reads files, including UNC paths, as data only; it never runs WSL/shell.
Only this exporter and its explicit private output root are write targets.
"""
from __future__ import annotations

import argparse
import hashlib
import re
import math
import os
from pathlib import Path
import sys
import time

sys.set_int_max_str_digits(200000)
from typing import Iterator, TextIO

ROWS, COLS, R4 = 149155, 92638, 4
PINS = {
    "matrix": "64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45",
    "rows": "455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f",
    "ops": "3e74455a4149990d3ee4c5dcfb6d32f9e6f3d93c42ad251caa8d3cf5f56a8236",
    "cert": "83722b0b9f9aea5fa01eef4914209a4ad163d9e75d3181b034c4985d38273ec2",
}
DEFAULT_ROOT = Path(r"\\wsl.localhost\Ubuntu\home\centauria")
DEFAULT_OUT = Path(__file__).resolve().parents[4] / ".scratch/agents/agent2-private/primitive-crt"


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for blob in iter(lambda: f.read(1 << 20), b""):
            h.update(blob)
    return h.hexdigest()


def mapped(value: str, prefix: Path) -> Path:
    if os.name == "nt" and value.startswith("/"):
        return prefix / value.lstrip("/")
    return Path(value)


def parse_int(s: str, base: int = 10) -> int:
    digits = "0123456789abcdefABCDEF" if base == 16 else "0123456789"
    if (not s or s[0] == "+" or not s.lstrip("-")
            or any(c not in digits for c in s.lstrip("-"))):
        raise ValueError(f"invalid numeric token {s!r}")
    return int(s, base)


def ints(f: TextIO, base: int = 10) -> Iterator[int]:
    for line in f:
        for token in line.split():
            yield parse_int(token, base)


def reconstruct_relation_fast(args):
    """Replay the pinned certificate, then only match literal active rows.
    It deliberately delegates global relation/gcd verification to the independently
    verified root GlobalWitness; the tape/certificate pins here assert its interface.
    This generator invokes no WSL/shell program and uses no committed cache.
    """
    paths = pinned_files(args)
    paths["rows_file"] = paths.pop("rows")
    d, piv, selected, nz, adds = replay_certificate(paths)
    q = dict(nz)
    coeff = [q.get(k, 0) for k in selected]
    assert len(coeff) == COLS and q[R4] == -d
    assert math.gcd(*coeff) == 1
    projection = args.projection.read_text(encoding="utf-8")
    print(f"PUBLIC_PROJECTION_SHA256 {hashlib.sha256(projection.encode('utf-8')).hexdigest()}", flush=True)
    prefix, after = projection.split("def keepCode (i : Nat)", 1)
    body = prefix.rsplit("private def keepCodePage (p : Nat) : Nat :=", 1)[1]
    pages = [int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]+)", body)]
    assert len(pages) == 1448
    keep = [(pages[j//64] >> (17*(j%64))) & ((1<<17)-1) for j in range(COLS)]
    assert len(set(keep)) == COLS and max(keep) < 92945
    rank = {r: k+1 for k, r in enumerate(selected)}
    rank[R4] = 0
    active = set(q)
    rows = {}
    for r, entries in sparse_rows(paths["matrix"]):
        if r in active:
            rows[r] = (rank[r], entries)
    assert set(rows) == active
    assert set(rank) - {R4} == set(selected)
    assert all(r == R4 or r in rank for r in q)
    assert all(0 <= r < ROWS for r in q)
    assert math.gcd(*coeff) == 1
    return d, coeff, rank, rows, keep


def pinned_files(args: argparse.Namespace) -> dict[str, Path]:
    prefix = Path(args.prefix)
    paths = {
        key: mapped(getattr(args, {"matrix": "matrix", "rows": "rows_file", "ops": "ops", "cert": "cert"}[key]), prefix)
        for key in PINS
    }
    for key, path in paths.items():
        digest = sha256(path)
        if digest != PINS[key]:
            raise ValueError(f"SHA-256 mismatch for {key}: {path}: {digest}")
        print(f"PINNED {key} {path} sha256={digest}", flush=True)
    return paths


def replay_certificate(paths: dict[str, Path]):
    # Keep the header separate while all integer fields remain strict.
    with paths["rows_file"].open("r", encoding="ascii", newline="") as f:
        it = f.read().split()
        if it[:4] != ["K28ROWS1", str(ROWS), str(COLS), str(COLS)]:
            raise ValueError("wrong selected-row header")
        selected = [parse_int(t) for t in it[4:]]
    if (len(selected) != COLS or any(a >= b for a, b in zip([-1] + selected, selected))
            or selected[-1] >= ROWS or R4 in selected):
        raise ValueError("selected rows are not strictly ordered and exclude row 4")
    chosen = set(selected)
    pivot, seen = [False] * ROWS, [False] * COLS
    adds, seeds = [], 0
    with paths["ops"].open("r", encoding="ascii", newline="") as f:
        tokens = ints_lax(f)
        if [next(tokens) for _ in range(3)] != ["K28INACTOPS1", str(ROWS), str(COLS)]:
            raise ValueError("wrong inactivation tape header")
        for tag in tokens:
            if tag == "+":
                d, s, k = [parse_int(next(tokens)) for _ in range(3)]
                if not (0 <= d < ROWS and 0 <= s < ROWS and d != s and s in chosen
                        and not pivot[d] and not pivot[s] and k):
                    raise ValueError("invalid tape addition")
                adds.append((d, s, k))
            elif tag == "p":
                r, c = parse_int(next(tokens)), parse_int(next(tokens))
                if not (r in chosen and 0 <= c < COLS and not pivot[r] and not seen[c]):
                    raise ValueError("invalid tape pivot")
                pivot[r], seen[c] = True, True
            elif tag == "s":
                c = parse_int(next(tokens))
                if not (0 <= c < COLS and not seen[c]):
                    raise ValueError("invalid tape seed")
                seen[c], seeds = True, seeds + 1
            else:
                raise ValueError(f"unknown tape token {tag!r}")
    if sum(seen) != COLS or sum(pivot) + seeds != COLS:
        raise ValueError("incomplete tape")
    with paths["cert"].open("r", encoding="ascii", newline="") as f:
        it = f.read().split()
    if it[:5] != ["K28ROWORDER2", str(ROWS), str(COLS), str(R4), "9954"] or seeds != 9954:
        raise ValueError("wrong primitive certificate header")
    values = [parse_int(t, 16) for t in it[5:]]
    residual = [i for i in selected if not pivot[i]]
    if not values or values[0] <= 0 or len(values) != 1 + len(residual) or len(residual) != 9954:
        raise ValueError("wrong compact witness width or sign")
    d = values[0]
    w = [0] * ROWS
    w[R4] = -d
    for i, v in zip(residual, values[1:]):
        w[i] = v
    for dest, src, k in reversed(adds):
        w[src] -= k * w[dest]
    assert w[R4] == -d
    nonzero = [(i, v) for i, v in enumerate(w) if v]
    g = 0
    for i, v in nonzero:
        assert i == R4 or i in chosen
        g = math.gcd(g, abs(v))
    assert g == 1
    print(f"TAPE_RECONSTRUCTED additions={len(adds)} residual={len(residual)} "
          f"nonzeroTotal={len(nonzero)} determinant_decimal_digits={len(str(d))} "
          f"determinant_gcd124_digit=({d % 1000}) gcd={g}", flush=True)
    return d, pivot, selected, nonzero, len(adds)


def ints_lax(f: TextIO) -> Iterator[str]:
    for line in f:
        yield from line.split()


def sparse_rows(path: Path) -> Iterator[tuple[int, list[tuple[int, int]]]]:
    with path.open("r", encoding="ascii", newline="") as f:
        head = f.readline().split()
        if head != [str(ROWS), str(COLS)]:
            raise ValueError("wrong source.sparse dimensions")
        for r in range(ROWS):
            tok = f.readline().split()
            if not tok or not tok[0].isdigit():
                raise ValueError(f"bad width at row {r}")
            width = int(tok[0])
            if len(tok) != 2 * width + 1:
                raise ValueError(f"wrong row width at {r}")
            entries, prev = [], -1
            for tj, tv in zip(tok[1::2], tok[2::2]):
                if (not tj.isdigit() or not tv.lstrip("-").isdigit() or tv.startswith("+")):
                    raise ValueError(f"bad number at source row {r}")
                j, v = int(tj), int(tv)
                if not prev < j < COLS or v == 0:
                    raise ValueError(f"unsorted/zero entry at source row {r}")
                prev = j
                entries.append((j, v))
            yield r, entries
        if f.read(1):
            raise ValueError("trailing sparse-matrix tokens")


SUPPORT = r'''import Mathlib.RingTheory.PrincipalIdealDomain

/-! Generic finite sparse relation checker.  Nothing is assumed about counts:
an incorrect, duplicate, malformed, or omitted term fails the finite proof. -/
namespace PrimitiveSupport

private def ordered : Nat → List Nat → Bool
  | _, [] => true
  | a, b :: bs => a < b && ordered b bs

private def orderedNone : List Nat → Bool
  | [] => true
  | b :: bs => ordered b bs

private theorem ordered_mem {a : Nat} {xs : List Nat} (h : ordered a xs = true)
    {x : Nat} (hx : x ∈ xs) : a < x := by
  cases xs with
  | nil => contradiction
  | cons b bs =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact h.1.trans (ordered_mem h.2 hx)

private theorem ordered_nodup {a : Nat} {xs : List Nat}
    (h : ordered a xs = true) : xs.Nodup := by
  cases xs with
  | nil => exact List.nodup_nil
  | cons b bs =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (List.nodup_cons).2 ⟨fun hm => (Nat.lt_irrefl _ (ordered_mem h.2 hm)), ordered_nodup h.2⟩

private theorem orderedNone_nodup {xs : List Nat} (h : orderedNone xs = true) : xs.Nodup := by
  cases xs with
  | nil => exact List.nodup_nil
  | cons b bs =>
    change ordered b bs = true at h
    exact List.nodup_cons.mpr
      ⟨fun hm => Nat.lt_irrefl b (ordered_mem h hm), ordered_nodup (xs := bs) h⟩

/-- A term is `(row, entry)`.  Large coefficients occur exactly once in the
balanced coefficient table, not once per matrix entry. -/
private def columnOK (q : Nat → ℤ) (a : Nat → ℤ)
    (j : Nat) (ts : List (Nat × ℤ)) : Bool :=
  orderedNone (ts.map Prod.fst) && ts.all fun t => decide
    (t.1 < j ∧ a t.1 = t.2 ∧ q t.1 * a t.1 ≠ 0)

private def columnSum (q a : Nat → ℤ) (ts : List (Nat × ℤ)) : ℤ :=
  ((ts.map Prod.fst).map fun i => q i * a i).sum

private def rowSupport (n : Nat) (a : Nat → ℤ) : Finset Nat :=
  (Finset.range n).filter fun j => a j ≠ 0

private def columnSupport (m : Nat) (q a : Nat → ℤ) : Finset Nat :=
  (Finset.range m).filter fun i => q i * a i ≠ 0

private theorem columnOK_sound {m : Nat} {q a : Nat → ℤ}
    {ts : List (Nat × ℤ)} (h : columnOK q a m ts = true) :
    (ts.map Prod.fst).Nodup ∧ (ts.map Prod.fst).toFinset ⊆ columnSupport m q a := by
  simp only [columnOK, Bool.and_eq_true] at h
  refine ⟨orderedNone_nodup h.1, ?_⟩
  intro i hi
  rcases List.mem_map.mp (List.mem_toFinset.mp hi) with ⟨t, ht, rfl⟩
  have hh := List.all_eq_true.mp h.2 t ht
  simp only [decide_eq_true_eq] at hh
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh.1, hh.2.2⟩

private theorem sum_support_card (m n : Nat) (q : Nat → ℤ) (a : Nat → Nat → ℤ) :
    ∑ j ∈ Finset.range n, (columnSupport m q (a · j)).card =
    ∑ i ∈ Finset.range m, if q i = 0 then 0 else (rowSupport n (a i)).card := by
  simp only [columnSupport, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : q i = 0 <;> simp [h, rowSupport, Finset.card_filter]

/-- Support completeness follows from a global count, not from a sampled sweep. -/
theorem support_complete {m n : Nat} {q : Nat → ℤ} {a : Nat → Nat → ℤ}
    {ts : Nat → List (Nat × ℤ)}
    (hvalid : ∀ j < n, columnOK q (a · j) m (ts j) = true)
    (htotal : ∑ j ∈ Finset.range n, (ts j).length =
      ∑ i ∈ Finset.range m, if q i = 0 then 0 else (rowSupport n (a i)).card)
    (j : Fin n) : ((ts j.val).map Prod.fst).toFinset = columnSupport m q (a · j.val) := by
  have hs k (hk : k ∈ Finset.range n) := columnOK_sound (hvalid k (Finset.mem_range.mp hk))
  have hj := Finset.mem_range.mpr j.isLt
  apply Finset.eq_of_subset_of_card_le (hs j.val hj).2
  by_contra! h
  have hlt : (∑ k ∈ Finset.range n, (((ts k).map Prod.fst).toFinset).card) <
      ∑ k ∈ Finset.range n, (columnSupport m q (a · k)).card :=
    Finset.sum_lt_sum (fun k hk => Finset.card_le_card (hs k hk).2) ⟨j.val, hj, h⟩
  rw [sum_support_card] at hlt
  have he : (∑ k ∈ Finset.range n, (((ts k).map Prod.fst).toFinset).card) =
      ∑ k ∈ Finset.range n, (ts k).length := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [List.toFinset_card_of_nodup (hs k hk).1, List.length_map]
  rw [he, htotal] at hlt
  exact (lt_irrefl _ hlt)

/-- Once support is complete, a sparse sum is the entire finite dot product. -/
theorem columnSum_eq_full {m : Nat} {q a : Nat → ℤ}
    {ts : List (Nat × ℤ)} (hvalid : columnOK q a m ts = true)
    (hfull : (ts.map Prod.fst).toFinset = columnSupport m q a) :
    columnSum q a ts = ∑ i : Fin m, q i.val * a i.val := by
  have h := columnOK_sound hvalid
  rw [columnSum, ← List.sum_toFinset _ h.1, hfull, Fin.sum_univ_eq_sum_range
    (fun i : Nat => q i * a i)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  have hp : ¬ q i * a i ≠ 0 := fun hp => hn (Finset.mem_filter.mpr ⟨hi, hp⟩)
  simp only [ne_eq, not_not] at hp
  exact hp

end PrimitiveSupport
'''


PACKED = r'''
namespace PrimitiveSupport
open Elkies28
open Elkies28.PackedCSR

private def rawProject (e : Entry) : Option (Fin 92638) :=
  if hi : FullData.invCode e.1 < 92638 then
    if (FullData.keep ⟨FullData.invCode e.1, hi⟩).val = e.1 then
      some ⟨FullData.invCode e.1, hi⟩
    else none
  else none

private def coverage (r : Nat) : Bool :=
  PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r) &&
  (PackedCSR.decode 131072 32 (FullData.rowCode r)).all
    (fun e => (rawProject e).isSome)

private theorem decoded_bounded {r : Nat} (h : coverage r = true) :
    ∀ e ∈ PackedCSR.decode 131072 32 (FullData.rowCode r),
      e.1 < 92945 ∧ 2 ≤ e.2 := by
  simp only [coverage, PackedCSR.rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  intro e he
  have heh := List.all_eq_true.mp h.1.1.1.2 e he
  simpa only [decide_eq_true_eq] using heh

private theorem rawProject_sound {e : Entry} {j : Fin 92638}
    (h : rawProject e = some j) {r : Fin 149155}
    (hu : UniqueCols (PackedCSR.decode 131072 32 (FullData.rowCode r.val)))
    (he : e ∈ PackedCSR.decode 131072 32 (FullData.rowCode r.val)) :
    FullData.A r j = PackedCSR.signed e.2 := by
  simp only [rawProject] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  have hj := Option.some.inj h
  have hraw : (FullData.keep ⟨FullData.invCode e.1, ‹_›⟩).val = e.1 := by assumption
  subst j
  simpa [FullData.A, PackedCSR.project_apply, hraw] using
    PackedCSR.lookup_eq_signed_of_mem hu he

private theorem rawProject_kept_raw {e : Entry} {j : Fin 92638}
    (h : rawProject e = some j) : e.1 = (FullData.keep j).val := by
  simp only [rawProject] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  have hj := Option.some.inj h
  have hraw : (FullData.keep ⟨FullData.invCode e.1, ‹_›⟩).val = e.1 := by assumption
  subst j
  exact hraw.symm

private theorem rawProject_injective {e f : Entry} {j : Fin 92638}
    (he : rawProject e = some j) (hf : rawProject f = some j) : e.1 = f.1 := by
  rw [rawProject_kept_raw he, rawProject_kept_raw hf]

private theorem signed_nonzero {k : Nat} (h : 2 ≤ k) : PackedCSR.signed k ≠ 0 := by
  cases k with
  | zero => omega
  | succ n => simp [PackedCSR.signed]; split <;> push_cast <;> omega

private theorem rawProject_repr {e : Entry} (h : (rawProject e).isSome = true) :
    ∃ hi : FullData.invCode e.1 < 92638,
      rawProject e = some ⟨FullData.invCode e.1,hi⟩ := by
  have hi : FullData.invCode e.1 < 92638 := by
    simp only [rawProject] at h
    split at h <;> try contradiction
    assumption
  refine ⟨hi, ?_⟩
  simp only [rawProject, dif_pos hi]
  by_cases hk : (FullData.keep ⟨FullData.invCode e.1,hi⟩).val = e.1
  · simp only [if_pos hk]
  · simp only [rawProject, dif_pos hi, if_neg hk, Option.isSome_none,
      Bool.false_eq_true] at h

private theorem signed_injective {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : PackedCSR.signed a = PackedCSR.signed b) : a = b := by
  simp only [PackedCSR.signed] at h
  split at h <;> split at h <;> omega

private def finDefault (a : Fin 92638 → Int) (j : Nat) : Int :=
  if hj : j < 92638 then a ⟨j,hj⟩ else 0

private def rowProject (r : Fin 149155) : List Nat :=
  (PackedCSR.decode 131072 32 (FullData.rowCode r.val)).map
    (fun e => FullData.invCode e.1)

private theorem row_project_nodup {r : Fin 149155} (h : coverage r.val = true) :
    (rowProject r).Nodup := by
  simp only [rowProject]
  have hu : (PackedCSR.decode 131072 32 (FullData.rowCode r.val)).map Prod.fst |>.Nodup :=
    PackedCSR.rowOK_unique (Bool.and_eq_true_iff.mp h).1
  apply List.Nodup.map_on (l := PackedCSR.decode 131072 32 (FullData.rowCode r.val)) ?_
    (List.Nodup.of_map Prod.fst hu)
  intro e he f hf heq
  have hce : (rawProject e).isSome := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e he
  have hcf : (rawProject f).isSome := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 f hf
  obtain ⟨hie,hpe⟩ := rawProject_repr hce
  obtain ⟨hif,hpf⟩ := rawProject_repr hcf
  have hef : (⟨FullData.invCode e.1,hie⟩ : Fin 92638) = ⟨FullData.invCode f.1,hif⟩ :=
    Fin.ext heq
  rw [hef] at hpe
  have hr := rawProject_injective hpe hpf
  have hse := PackedCSR.lookup_eq_signed_of_mem (PackedCSR.rowOK_unique (Bool.and_eq_true_iff.mp h).1) he
  have hsf := PackedCSR.lookup_eq_signed_of_mem (PackedCSR.rowOK_unique (Bool.and_eq_true_iff.mp h).1) hf
  rw [hr, hsf] at hse
  exact Prod.ext hr (signed_injective (decoded_bounded h e he).2 (decoded_bounded h f hf).2 hse.symm)

private theorem row_support_eq {r : Fin 149155} (h : coverage r.val = true) :
    PrimitiveSupport.rowSupport 92638 (finDefault (FullData.A r)) = (rowProject r).toFinset := by
  ext j
  simp only [PrimitiveSupport.rowSupport, Finset.mem_filter, Finset.mem_range,
    rowProject, List.mem_toFinset, List.mem_map]
  constructor
  · intro hv
    have hj := hv.1
    rw [finDefault, dif_pos hj] at hv
    have hm : (FullData.keep ⟨j,hj⟩).val ∈
        (PackedCSR.decode 131072 32 (FullData.rowCode r.val)).map Prod.fst := by
      by_contra hn
      exact hv.2 (PackedCSR.lookup_eq_zero_of_notMem hn)
    rcases List.mem_map.mp hm with ⟨e, he, hraw⟩
    refine ⟨e, he, ?_⟩
    rw [hraw, FullData.inv_keep]
  · rintro ⟨e, he, hj⟩
    have hcAll := (Bool.and_eq_true_iff.mp h).2
    have hc : (rawProject e).isSome = true := List.all_eq_true.mp hcAll e he
    obtain ⟨hi,hk⟩ := rawProject_repr hc
    have hs := rawProject_sound hk (PackedCSR.rowOK_unique (Bool.and_eq_true_iff.mp h).1) he
    have hb := decoded_bounded h e he
    subst j
    refine ⟨hi, ?_⟩
    simp only [finDefault, dif_pos hi]
    rw [hs]
    exact signed_nonzero hb.2

private theorem row_support_card {r : Fin 149155} (h : coverage r.val = true) :
    (rowProject r).length = (PrimitiveSupport.rowSupport 92638 (finDefault (FullData.A r))).card := by
  rw [row_support_eq h, List.toFinset_card_of_nodup (row_project_nodup h)]

end PrimitiveSupport
'''


TREES = r'''
inductive BTree (α : Type) where
  | empty : BTree α
  | leaf (value : α) : BTree α
  | node (left right : BTree α) : BTree α
deriving Repr

/-- O(log(size), lookup span) for balanced data; a page leaf stores 64 entries.
There is no linear linked-list traversal through the 92,639-row list. -/
private def treeGet (t : BTree α) (start stop i : Nat) (default : α) : α :=
  if i < start ∨ stop ≤ i then default else
    match t with
    | .empty => default
    | .leaf value => value
    | .node left right =>
      let mid := start + (stop - start) / 2
      if i < mid then treeGet left start mid i default
      else treeGet right mid stop i default

private def pageGet (j : Nat) (t : BTree (List (List (Nat × ℤ)))) : List (Nat × ℤ) :=
  (treeGet t 0 1448 (j / 64) .empty).getD (j % 64) []
'''


# Direct indexed rows.  All operations are kernel Int arithmetic; no dense
# 92638-column integer arrays and no mod-two modular replacement occur here.
DIRECT = r'''
namespace PrimitiveSupport
open Elkies28 Elkies28.PackedCSR

/-- One event is `(row << 18 | slot, raw column, field, coefficient, column sum)`.
The accumulator makes the full sparse sum a single straight-line computation. -/
abbrev DirectTerm := Nat × Nat × Nat × ℤ × ℤ

private def checkDirectWith (rowCode : Nat → Nat) (q : Nat → ℤ)
    (slotOfRow : Nat → Nat) (stop : Nat) (ts : List DirectTerm) : Bool :=
  ts.all fun t =>
    let r := t.1 >>> 18
    let p := t.1 &&& 262143
    let e := entryAt (rowCode r) p
    decide (r < stop ∧ p < (rowCode r) % 131072 ∧ slotOfRow r < 92639) &&
    decide (e.1 = t.2.1 ∧ e.2 = t.2.2.1 ∧ q (slotOfRow r) = t.2.2.2.1 ∧
      t.2.2.2.2 = q (slotOfRow r) * (PackedCSR.signed e.2))

/-- Direct projection is nonzero: the generated `invCode` chooses a retained
column, checked by `FullData.ExactInput.roundTripCheck`. -/
private def projectedEntry (r c : Nat) : ℤ :=
  if hr : r < 149155 then
    if hc : c < 92638 then FullData.A ⟨r, hr⟩ ⟨c, hc⟩ else 0
  else 0

private theorem decoded_bounds_exact {r : Nat}
    (h : FullData.ExactInput.rowCheck r = true) :
    ∀ e ∈ PackedCSR.decode 131072 32 (FullData.rowCode r), e.1 < 92945 ∧ 2 ≤ e.2 := by
  intro e he
  have hs := FullData.ExactLogic.checkWords_sound h
  have hraw : 0 ≤ e.1 := hs.2.1 e.1 (List.mem_map.mpr ⟨e, he, rfl⟩)
  obtain ⟨k, hk, heq⟩ := (PackedCSR.mem_decode_iff_exists_entryAt _ e).mp he
  subst e
  simp [PackedCSR.entryAt, PackedCSR.wordAt, PackedCSR.unpackWord]
'''


def reconstruct_relation(args):
    paths = pinned_files(args)
    paths["rows_file"] = paths.pop("rows")
    d, piv, selected, nz, adds = replay_certificate(paths)
    q = dict(nz)
    coeff = [q.get(k, 0) for k in selected]
    assert len(coeff) == COLS and q[R4] == -d
    assert len(nz) == sum(v != 0 for v in coeff) + 1
    assert math.gcd(*coeff) == 1
    projection = args.projection.read_text(encoding="utf-8")
    prefix, after = projection.split("def keepCode (i : Nat)", 1)
    body = prefix.rsplit("private def keepCodePage (p : Nat) : Nat :=", 1)[1]
    pages = [int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]+)", body)]
    if len(pages) != 1448:
        raise ValueError("unexpected public keepCodePage structure")
    keep = [(pages[j//64] >> (17*(j%64))) & ((1<<17)-1)
            for j in range(COLS)]
    assert len(set(keep)) == COLS and max(keep) < 92945
    rank = {r : k for k,r in enumerate(selected)}
    per_row = [[] for _ in range(COLS+1)]
    per_col = [[] for _ in range(COLS)]
    source_nnz = active_nnz = 0
    for r, entries in sparse_rows(paths["matrix"]):
        source_nnz += len(entries)
        if rank.get(r) is not None:
            k = rank[r]+1
        elif r == R4:
            k = 0
        else:
            continue
        active_nnz += len(entries)
        # Zero coefficient rows are not occurrences in the finite relation,
        # although their full row data remains in the publicly pinned matrix.
        if q.get(r) == 0:
            continue
        for j, v in entries:
            # source.sparse is precisely the retained projection, not the raw
            # 92945-column source. Bind it below to FullData.A computationally.
            per_row[k].append(j)
            per_col[j].append((k,v))
    for entries in per_row:
        entries.sort()
    for entries in per_col:
        entries.sort()
    print(f"RELATION_DATA d={d} selected={len(coeff)} zero_destinations={coeff.count(0)} "
          f"nonzero_selected={sum(v!=0 for v in coeff)} full_nonzero={len(nz)} "
          f"source_nnz={source_nnz} active_nnz={active_nnz} "
          f"retained_terms={sum(len(x) for x in per_col)}",flush=True)
    return d,selected,coeff,per_row,per_col,source_nnz,active_nnz


def lean_int(v: int) -> str:
    return f"({v} : Int)"


def balanced(values, leaf) -> str:
    """Depth-log balanced constant-expression tree."""
    if not values:
        return "BTree.empty"
    if len(values) == 1:
        return f"(BTree.leaf {leaf(values[0])})"
    cut = len(values) // 2
    return f"(BTree.node {balanced(values[:cut],leaf)} {balanced(values[cut:],leaf)})"


def export_full(args, d: int, selected: list[int], coeff: list[int],
                per_row: list[list[int]], per_col: list[list[tuple[int,int]]],
                source_nnz: int, active_nnz: int) -> Path:
    root = mapped(args.out, Path(args.prefix))
    if root.exists() and not (args.force or args.yes):
        # Never delete anything: output paths are versioned and fresh by default.
        raise FileExistsError(f"private output root exists; choose a fresh --out or --force")
    root.mkdir(parents=True, exist_ok=True)
    data = root / "bits"
    data.mkdir(parents=True, exist_ok=True)
    (root / "FINITE_ROOT").write_text("private generated Lean only; full theorem not yet built\n", encoding="utf-8")
    # ExactChecks supplies retained-column coverage and canonical signed rows.
    (root / "Core.lean").write_text("import FullData.ExactChecks\n" + SUPPORT + PACKED[:-1] + INFRA, encoding="utf-8")
    (root / "Support.lean").write_text("import Core\n", encoding="utf-8")
    (root / "Trees.lean").write_text("import FullData.Matrix\n" + TREES, encoding="utf-8")
    q, rows = coeff + [-d], selected + [R4]
    assert len(q) == len(rows) == COLS + 1
    # The signed coefficient data occur once in a table and once per incident
    # term, so a global semantic columnOK check can bind each occurrence.
    content = ["import Trees\n\nnamespace PrimitiveData\n",
               f"def slotCount : Nat := {COLS+1}\n",
               f"def determinant : Int := {d}\n",
               f"def rowTree : BTree Nat := {balanced(rows,str)}\n",
               f"def coeffTree : BTree Int := {balanced(q,lean_int)}\n",
               f"def sourceRow (i : Nat) : Nat := treeGet rowTree 0 slotCount i 0\n",
               f"def coeffAt (i : Nat) : Int := treeGet coeffTree 0 slotCount i 0\n",
               "end PrimitiveData\n"]
    (root / "Metadata.lean").write_text("".join(content), encoding="utf-8")
    print("EMITTING columns 1448 pages",flush=True)
    pages = []
    for start in range(0, COLS, 64):
        page = []
        for j in range(start, min(start + 64, COLS)):
            entries = [(COLS, v) for k, v in per_col[j] if k == 0]
            entries += [(k + 1, v) for k,v in per_col[j] if k != 0]
            entries = [f"({slot}, {lean_int(v)})" for slot,v in entries]
            page.append("[" + ", ".join(entries) + "]")
        pages.append("[" + ", ".join(page) + "]")
    assert all(v != 0 and q[k] != 0 for xs in per_col for k, v in xs)
    refs = []
    # 8 balanced 181-column-page modules keep module memory bounded and allow
    # exactly two concurrent Lean jobs, with no public/shared output files.
    for k,start in enumerate(range(0,len(pages),181)):
        group = pages[start:start+181]
        namespace = f"ColumnData{start:06d}"
        (data / f"{namespace}.lean").write_text(
            "import Trees\nnamespace PrimitiveData\n"
            f"def chunk : BTree (List (List (Nat × Int))) := {balanced(group,lambda s:s)}\n"
            "end PrimitiveData\n", encoding="utf-8")
        print(f"EMIT_CHUNK {k} pages={start}:{start+len(group)}",flush=True)
        refs.append(f".leaf {namespace}.chunk")
    (root / "Columns.lean").write_text(
        "import Metadata\n" + "".join(f"import bits.{x[6:]}\n" for x in refs) +
        "\nnamespace PrimitiveData\n"
        f"def termsPerColumn : Nat := {sum(map(len,per_col))}\n"
        f"def columnTree : BTree (List (List (Nat × Int))) := {balanced(refs,lambda s:s)}\n"
        "def column (j : Nat) : List (Nat × Int) := pageGet j columnTree\n"
        "end PrimitiveData\n", encoding="utf-8")
    # Explicit finite Bézout identity; the gcd theorem is separately obtained
    # from the complete list of divisibility constraints, not from this alone.
    # Carry an actual signed Bezout pair through incremental gcd.  If the data
    # happen to contain ±1, this naturally collapses to a single nonzero term.
    g, u = d, 1
    for k,v in enumerate(q[:-1]):
        if v:
            ng,a,b = xgcd(g,v)
            u,vs = a*u, [(i,a*c) for i,c in vs] + [(k,b)]
            g = ng
    assert g == 1 and d*u + sum(v*q[k] for k,v in vs) == 1
    vs = vmerge(vs,[])
    with (root / "Bezout.lean").open("w", encoding="utf-8") as f:
        f.write("import Metadata\n\nnamespace PrimitiveData\n")
        f.write(f"def bezoutD : Int := {u}\n")
        f.write(f"def bezoutTerms : List (Nat × Int) := [")
        f.write(", ".join(f"({k}, {lean_int(v)})" for k,v in vs))
        f.write("]\nend PrimitiveData\n")
    # It is deterministic and does not require a per-row all-columns boolean.
    rowcounts = [0 if v == 0 else len(per_row[i+1]) for i,v in enumerate(coeff)]
    rowcounts.append(len(per_row[0]))
    print(f"MATRIX_DATA source_nnz={source_nnz} active_nnz={active_nnz} retained_terms={sum(map(len,per_col))} coeff_negative_one={coeff.count(-1)} coeff_positive_one={coeff.count(1)}", flush=True)
    assert sum(rowcounts) == sum(map(len,per_col))
    (root / "RowCounts.lean").write_text(
        "import Metadata\n\nnamespace PrimitiveData\n"
        f"def rowCounts : List Nat := [{', '.join(map(str,rowcounts))}]\n"
        "end PrimitiveData\n", encoding="utf-8")
    print(f"WROTE_PRIVATE {root} files=7+bits terms={sum(map(len,per_col))} nonzero={sum(v != 0 for v in q)}", flush=True)
    return root


def xgcd(a: int, b: int) -> tuple[int, int, int]:
    """Signed returned pair (not the abs-normalized Int.gcd_ab convention)."""
    if a < 0:
        g, u, v = xgcd(-a, b)
        return g, -u, v
    if b < 0:
        g, u, v = xgcd(a, -b)
        return g, u, -v
    r0, r1, x0, x1, y0, y1 = a, b, 1, 0, 0, 1
    while r1:
        q = r0 // r1
        r0, r1, x0, x1, y0, y1 = r1, r0-q*r1, x1, x0-q*x1, y1, y0-q*y1
    assert r0 == a*x0 + b*y0
    return r0, x0, y0


def vmerge(a, b):
    out = dict(a)
    for k,v in b:
        out[k] = out.get(k,0) + v
    return sorted((k,v) for k,v in out.items() if v)


INFRA = r'''
namespace PrimitiveSupport

/-- Nat-indexed finite data; Fin-indexed theorem interfaces stay outside data. -/
private def rowRecord (n : Nat) (rows : Nat → Nat) : Bool :=
  (List.range (n-1)).all (fun i => decide (rows i < 149155 ∧ rows i < rows (i+1))) &&
  decide (n ≥ 2 ∧ rows (n-1) = 4 ∧ rows (n-2) < 4)

private def totalTerms (n : Nat) (ts : Nat → List (Nat × Int)) : Nat :=
  (List.range n).foldr (fun j s => (ts j).length + s) 0

private def totalRowSupports (m n : Nat) (q : Nat → Int) (a : Nat → Nat → Int) : Nat :=
  (List.range m).foldr (fun i s => (if q i = 0 then 0 else (rowSupport n (a i)).card) + s) 0

private theorem totalTerms_eq (n : Nat) (ts : Nat → List (Nat × Int)) :
    totalTerms n ts = ∑ j ∈ Finset.range n, (ts j).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, totalTerms, List.range_succ, List.foldr_append,
      List.foldr_cons, List.foldr_nil, ← totalTerms]

private theorem totalRowSupports_eq (m n : Nat) (q : Nat → Int) (a : Nat → Nat → Int) :
    totalRowSupports m n q a =
      ∑ i ∈ Finset.range m, if q i = 0 then 0 else (rowSupport n (a i)).card := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, totalRowSupports, List.range_succ,
      List.foldr_append, List.foldr_cons, List.foldr_nil, ← totalRowSupports]

private theorem rowRecord_bounds {n : Nat} {rows : Nat → Nat}
    (h : rowRecord n rows = true) {i : Nat} (hi : i < n) : rows i < 149155 := by
  simp only [rowRecord, decide_eq_true_eq, Bool.and_eq_true] at h
  have ha := h.1
  by_cases hl : i < n-1
  · exact (of_decide_eq_true (List.all_eq_true.mp ha i (List.mem_range.mpr hl))).1
  · have hb : rows (n-2) < 4 := h.2.2.2
    have hstep (k : Nat) (hk : k < n-1) : rows k < rows (k+1) :=
      (of_decide_eq_true (List.all_eq_true.mp ha k (List.mem_range.mpr hk))).2
    have hmon : StrictMonoOn (fun i => rows i) (Set.Iio n) := by
      apply strictMonoOn_of_lt_succ Set.ordConnected_Iio
      intro k hk hkn hks
      simpa only [Order.succ_eq_add_one] using hstep k (by simp only [Set.mem_Iio] at hks; omega)
    have hh := hmon.monotoneOn (show i ∈ Set.Iio n from hi)
      (show n-2 ∈ Set.Iio n by simp; omega) (by omega)
    omega

private theorem rowRecord_last_ne {n : Nat} {rows : Nat → Nat}
    (h : rowRecord n rows = true) {i : Nat} (hi : i < n-1) : rows i ≠ 4 := by
  simp only [rowRecord, decide_eq_true_eq, Bool.and_eq_true] at h
  have ha := h.1
  have hstep (k : Nat) (hk : k < n-1) : rows k < rows (k+1) :=
    (of_decide_eq_true (List.all_eq_true.mp ha k (List.mem_range.mpr hk))).2
  have hmon : StrictMonoOn (fun i => rows i) (Set.Iio n) := by
    apply strictMonoOn_of_lt_succ (n := n)
    intro k hk
    exact hstep k (by omega)
  have hh := hmon.monotoneOn (show i ∈ Set.Iio n by simp; omega)
    (show n-2 ∈ Set.Iio n by simp; omega) (by omega)
  omega

private theorem rowRecord_last {n : Nat} {rows : Nat → Nat}
    (h : rowRecord n rows = true) : Set.InjOn rows (Set.Iio n) := by
  simp only [rowRecord, decide_eq_true_eq, Bool.and_eq_true] at h
  have hstep (k : Nat) (hk : k < n-1) : rows k < rows (k+1) :=
    (of_decide_eq_true (List.all_eq_true.mp h.1 k (List.mem_range.mpr hk))).2
  have hmon : StrictMonoOn (fun i => rows i) (Set.Iio n) := by
    apply strictMonoOn_of_lt_succ (n := n)
    intro k hk
    exact hstep k (by omega)
  exact hmon.injOn

private def rangeGCDN (n : Nat) (q : Nat → Int) : Nat :=
  (List.range n).foldr (fun i g => Nat.gcd (q i).natAbs g) 0

private theorem rangeGCDN_dvd (n : Nat) (q : Nat → Int)
    (i : Nat) (hi : i ∈ List.range n) : rangeGCDN n q ∣ (q i).natAbs := by
  unfold rangeGCDN
  generalize List.range n = xs at hi ⊢
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hi with rfl | hm
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (ih hm)

private theorem univ_gcd_of_range_gcd {n : Nat} (q : Nat → Int)
    (h : rangeGCDN n q = 1) : Finset.univ.gcd (fun i : Fin n => q i.val) = 1 := by
  calc
    _ = normalize (Finset.univ.gcd fun i : Fin n => q i.val) := Finset.normalize_gcd.symm
    _ = 1 := normalize_eq_one.mpr (isUnit_of_dvd_one (by
        apply Int.natAbs_dvd_natAbs.mp
        have hv : rangeGCDN n q ∣ Finset.univ.gcd fun i : Fin n => q i.val :=
          Finset.dvd_gcd (fun (i : Fin n) (_ : i ∈ Finset.univ) =>
            Int.natAbs_dvd_natAbs.mpr (rangeGCDN_dvd n q i.val (List.mem_range.mpr i.isLt)))
        rw [h] at hv
        simpa only [Int.natAbs_one, normalize_int_eq_abs] using hv))

end PrimitiveSupport
'''


SMALL_MODEL = r'''import Support
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace PrimitiveModel
open PrimitiveSupport Matrix

private def q : Nat → Int := fun i => ![2,-1,0,-4] ⟨i % 4, by omega⟩
private def a : Nat → Nat → Int := fun i j =>
  ![![2,0,4], ![0,4,0], ![5,5,5], ![1,-1,2]]
    ⟨i % 4, by omega⟩ ⟨j % 3, by omega⟩
private def terms (j : Nat) : List (Nat × Int) :=
  match j with
  | 0 => [(0,2), (3,1)]
  | 1 => [(1,4), (3,-1)]
  | 2 => [(0,4), (3,2)]
  | _ => []

private def valid (j : Nat) : Bool := columnOK q (a · j) 4 (terms j)
private theorem valid_all (j : Nat) (hj : j < 3) : valid j = true := by
  interval_cases j <;> decide +kernel
private def qFinite : Fin 4 → Int := ![2,-1,0,-4]
private def rowMatrix : Matrix (Fin 4) (Fin 3) Int := ![
  ![2,0,4], ![0,4,0], ![5,5,5], ![1,-1,2]]
private theorem positive_vecMul : qFinite ᵥ* rowMatrix = 0 := by decide
private theorem positive_selected : (![2,-1,0] : Fin 3 → Int) ᵥ*
    (![![2,0,4], ![0,4,0], ![5,5,5]] : Matrix (Fin 3) (Fin 3) Int) =
    (4 : Int) • ![1,-1,2] := by decide
private theorem total : ∑ j ∈ Finset.range 3, (terms j).length =
    ∑ i ∈ Finset.range 4, if q i = 0 then 0 else (rowSupport 3 (a i)).card := by decide
private theorem complete (j : Fin 3) : ((terms j.val).map Prod.fst).toFinset =
    columnSupport 4 q (a · j.val) := support_complete valid_all total j

private theorem positive (j : Fin 3) : ∑ i : Fin 4, q i.val * a i.val j = 0 := by
  rw [← columnSum_eq_full (valid_all j.val j.isLt) (complete j)]
  fin_cases j <;> decide +kernel
private theorem no_row4 : ∀ i : Fin 3, i.val ≠ 3 := fun i => by omega
private theorem gcd_positive : Finset.univ.gcd (fun i : Fin 3 => q i.val) = 1 := by decide

private def badDuplicate : List (Nat × Int) := [(0,2), (0,2), (3,1)]
private def badWrongEntry : List (Nat × Int) := [(0,-99), (3,1)]
private def badMissing : List (Nat × Int) := [(0,2)]
private theorem malformed_duplicate : columnOK q (a · 0) 4 badDuplicate = false := by decide
private theorem malformed_entry : columnOK q (a · 0) 4 badWrongEntry = false := by decide
private theorem malformed_missing_valid_but_not_a_relation :
    columnOK q (a · 0) 4 badMissing = true ∧ columnSum q (a · 0) badMissing = 4 := by decide
private theorem missing_cannot_pass_completion_count :
    ∑ j ∈ Finset.range 3, (if j = 0 then badMissing else terms j).length ≠
    ∑ i ∈ Finset.range 4, if q i = 0 then 0 else (rowSupport 3 (a i)).card := by decide
private theorem gcd_negative : Finset.univ.gcd ![(-2:Int),2] ≠ 1 := by decide
#print axioms positive
#print axioms positive_vecMul
#print axioms positive_selected
#print axioms malformed_duplicate
#print axioms malformed_entry
#print axioms missing_cannot_pass_completion_count
end PrimitiveModel
'''


BOUNDED_CORE = r'''import FullData.Matrix
import K28PackedEntryAt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K28PrimitiveBounded
open Elkies28 Elkies28.PackedCSR
open scoped BigOperators

structure Term where
  row : Nat
  position : Nat
  column : Nat
  field : Nat
  coefficient : Int
  value : Int
  deriving Repr

private def termOK (t : Term) : Bool :=
  rowOK 92945 131072 32 (FullData.rowCode t.row) &&
  decide (t.row < 149155 ∧ t.row ≠ 4 ∧
    t.position < FullData.rowCode t.row % 131072 ∧
    PackedCSR.entryAt (FullData.rowCode t.row) t.position = (t.column, t.field) ∧
    t.value = t.coefficient * PackedCSR.signed t.field)

private def blockOK (c : Nat) (ts : List Term) (det : Int) : Bool :=
  decide (c < 92638) &&
  (ts.all (fun t => termOK t && decide (FullData.keepCode c = t.column)) &&
  decide ((ts.map Term.value).sum =
    det * PackedCSR.lookup (PackedCSR.decode 131072 32 (FullData.rowCode 4))
      (FullData.keepCode c)))

private theorem termOK_bounds {t : Term} (h : termOK t = true) :
    t.row < 149155 ∧ t.row ≠ 4 := by
  simp only [termOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2.1, h.2.2.1⟩

private theorem direct_contribution {t : Term} (h : termOK t = true) :
    t.coefficient * PackedCSR.lookup (PackedCSR.decode 131072 32
      (FullData.rowCode t.row)) t.column = t.value := by
  simp only [termOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hk : PackedCSR.lookup (PackedCSR.decode 131072 32
      (FullData.rowCode t.row)) t.column = PackedCSR.signed t.field := by
    calc
      _ = PackedCSR.lookup (PackedCSR.decode 131072 32 (FullData.rowCode t.row))
          (PackedCSR.entryAt (FullData.rowCode t.row) t.position).1 :=
        congrArg (fun raw => PackedCSR.lookup (PackedCSR.decode 131072 32
          (FullData.rowCode t.row)) raw) (congrArg Prod.fst h.2.2.2.2.1).symm
      _ = PackedCSR.signed (PackedCSR.entryAt (FullData.rowCode t.row) t.position).2 :=
        PackedCSR.lookup_eq_signed_entryAt h.1 h.2.2.2.1 rfl
      _ = _ := congrArg (fun field => PackedCSR.signed field)
        (congrArg Prod.snd h.2.2.2.2.1)
  rw [hk]
  exact h.2.2.2.2.2.symm

private theorem actual_contribution {c : Nat} {t : Term}
    (h : termOK t = true) (hp : FullData.keepCode c = t.column)
    (hr : t.row < 149155) (hc : c < 92638) :
    t.coefficient * FullData.A ⟨t.row, hr⟩ ⟨c, hc⟩ = t.value := by
  change t.coefficient * PackedCSR.lookup (PackedCSR.decode 131072 32
      (FullData.rowCode t.row)) ((FullData.keep ⟨c,hc⟩).val) = t.value
  simp only [FullData.keep, hp, Fin.val_mk]
  exact direct_contribution h

private theorem block_sum {c : Nat} {ts : List Term}
    {det : Int} (h : blockOK c ts det = true) :
    (ts.map (fun t => t.coefficient * PackedCSR.lookup
      (PackedCSR.decode 131072 32 (FullData.rowCode t.row))
      (FullData.keepCode c))).sum =
    det * PackedCSR.lookup (PackedCSR.decode 131072 32 (FullData.rowCode 4))
      (FullData.keepCode c) := by
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs : ∀ t ∈ ts, termOK t = true ∧ FullData.keepCode c = t.column := by
    intro t ht
    have hh := List.all_eq_true.mp h.2.1 t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh
  calc
    _ = (ts.map Term.value).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      rw [(hs t ht).2]
      exact direct_contribution (hs t ht).1
    _ = _ := h.2.2

/-- The compiled finite sparse kernel proves a real raw-column relation and
its source-row exclusion, not small-model correctness or a global relation. -/
theorem bounded_product {c : Nat} {ts : List Term} {det : Int}
    (h : blockOK c ts det = true) :
    (ts.map (fun t => t.coefficient * PackedCSR.lookup
      (PackedCSR.decode 131072 32 (FullData.rowCode t.row))
      (FullData.keepCode c))).sum =
    det * PackedCSR.lookup (PackedCSR.decode 131072 32 (FullData.rowCode 4))
      (FullData.keepCode c) ∧ (∀ t ∈ ts, t.row < 149155 ∧ t.row ≠ 4) := by
  refine ⟨block_sum h, fun t ht => ?_⟩
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hh := List.all_eq_true.mp h.2.1 t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  exact termOK_bounds hh.1

private def matrixTerm (c : Nat) (t : Term) : Int :=
  if hr : t.row < 149155 then
    if hc : c < 92638 then
      t.coefficient * FullData.A ⟨t.row, hr⟩ ⟨c, hc⟩
    else 0
  else 0

private def matrixDet (det : Int) (c : Nat) : Int :=
  if hc : c < 92638 then det * FullData.A ⟨4, by decide⟩ ⟨c, hc⟩ else 0

/-- An actual finite `FullData.A` product, with row four occurring only in
`matrixDet`; there are no valid-band approximations in this statement. -/
theorem bounded_matrix_product {c : Nat} {ts : List Term}
    {det : Int} (h : blockOK c ts det = true) :
    (ts.map (matrixTerm c)).sum = matrixDet det c := by
  have hs := block_sum h
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hall : ∀ t ∈ ts, termOK t = true ∧ FullData.keepCode c = t.column := by
    intro t ht
    have hh := List.all_eq_true.mp h.2.1 t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh
  calc
    _ = (ts.map Term.value).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      have hb := termOK_bounds (hall t ht).1
      simp only [matrixTerm, dif_pos hb.1, dif_pos h.1]
      exact actual_contribution (hall t ht).1 (hall t ht).2 hb.1 h.1
    _ = (ts.map (fun t => t.coefficient * PackedCSR.lookup
      (PackedCSR.decode 131072 32 (FullData.rowCode t.row))
      (FullData.keepCode c))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      rw [(hall t ht).2]
      exact (direct_contribution (hall t ht).1).symm
    _ = _ := hs
    _ = _ := by
      simp only [matrixDet, h.1, dite_true]
      rfl

/-- A wrong pointer is rejected without `native_decide`. -/
private def malformedProbe : Term := ⟨0, 0, 0, 0, 0, 0⟩
example : blockOK 0 [malformedProbe] 1 = false := by decide
end K28PrimitiveBounded
'''


def emit_bounded(args):
    """Emit exact real bounded column data; this is not a full primitive theorem."""
    start = time.perf_counter()
    d, coeff, rank, rows, keep = reconstruct_relation_fast(args)
    print(f"BOUNDED_REPLAY_SECONDS {time.perf_counter()-start:.3f}", flush=True)
    sys.set_int_max_str_digits(1000000)
    q = dict(zip([4] + [r for r in rank if r != 4], [-d] + coeff))
    q[R4] = -d
    # source.sparse omits ignored raw coordinates, so encode positions from
    # the public rowCode bitstream rather than guessing a retained-list index.
    payload = (Path(__file__).resolve().parents[4] / "proof/FullData/Payload.lean").read_text(encoding="utf-8")
    print(f"PUBLIC_PAYLOAD_SHA256 {hashlib.sha256(payload.encode('utf-8')).hexdigest()}", flush=True)
    prefix = payload.split("def rowCode (i : Nat)", 1)[0]
    body = prefix.rsplit("private def rowCodePage (p : Nat) : Nat :=", 1)[1]
    code_pages = [int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]+)", body)]
    assert len(code_pages) == (ROWS + 15) // 16 and ROWS % 16 == 3
    def row_code(r):
        return (code_pages[r//16] >> (586*(r%16))) & ((1<<586)-1)
    def raw_entries(r):
        code = row_code(r)
        out = []
        for p in range(code % 131072):
            word = (code >> (17 + 22*p)) & ((1<<22)-1)
            out.append((word % 131072, (word // 131072) % 32, p))
        return out
    # Row 4 is the RHS not a selected term. Other selected rows use the actual
    # sparse coefficient q[source-row], not the retained matrix value.
    position_by_row = {r: {} for r in q if r != R4}
    # Sign is checked against the raw field by the kernel, not trusted here.
    retained = set(keep)
    for r in rows:
        if r == R4:
            continue
        raw = raw_entries(r)
        assert all(field % 32 != 0 for _, field, _ in raw)
        positions = {col: (p, field) for col, field, p in raw if col in retained}
        # The public row payload may contain the raw seven selectors deleted in
        # the integer tape solve. `source.sparse` is its reduced projection;
        # therefore required positions are exactly the surviving intersection.
        assert retained.intersection(positions) == {keep[j] for j,_ in rows[r][1]}
        assert len(positions) + sum(col not in retained for col, _, _ in raw) == len(raw)
        for j, v in rows[r][1]:
            position_by_row[r][j] = positions[keep[j]]
    root = mapped(args.out, Path(args.prefix))
    if root.exists() and not (args.force or args.yes):
        raise FileExistsError(f"private output exists: {root}")
    root.mkdir(parents=True, exist_ok=True)
    print(f"BOUNDED_DATA_PREP_SECONDS {time.perf_counter()-start:.3f}", flush=True)
    # The first two selected coefficients already have gcd one in this replay.
    # This literal pair proves primitivity if treated as a cover, while full
    # coefficient support/completeness remains outside the bounded kernel.
    gcd_pair = None
    for r in rank:
        if r == R4:
            continue
        if gcd_pair is not None and math.gcd(gcd_pair[1], q[r]) == 1:
            gcd_pair = [gcd_pair, (r, q[r])]
            break
        if gcd_pair is None:
            gcd_pair = (r, q[r])
    assert gcd_pair and math.gcd(gcd_pair[0][1], gcd_pair[1][1]) == 1
    (root / "GcdCertificate.lean").write_text(
        "import Core\n\nnamespace K28PrimitiveBounded\n"
        "def gcdPair : Int × Int := " +
        f"({lean_int(gcd_pair[0][1])}, {lean_int(gcd_pair[1][1])})\n"
        "def gcdPair_rows : Nat × Nat := " +
        f"({gcd_pair[0][0]}, {gcd_pair[1][0]})\n"
        "theorem gcd_one_certificate : Int.gcd gcdPair.1 gcdPair.2 = 1 := by decide +kernel\n"
        "theorem gcd_rows_not_rhs : gcdPair_rows.1 ≠ 4 ∧ gcdPair_rows.2 ≠ 4 := by decide\n"
        "#print axioms gcd_one_certificate\n#print axioms gcd_rows_not_rhs\n"
        "end K28PrimitiveBounded\n", encoding="utf-8")
    width = min(COLS - args.column_start, args.columns)
    if width <= 0 or not 0 <= args.column_start < COLS:
        raise ValueError("bounded column range must lie in 0..92637")
    (root / "STATUS.txt").write_text(
        "Bounded real signed data, not a full 92638-column theorem.\n"
        "Each valid positive column binds a finite coefficient*FullData.A sum to\n"
        "d*FullData.A(row4); row4 is excluded by computation from selected terms.\n"
        "No global support completeness, vector theorem, or coefficient gcd\n"
        "is asserted by this bounded kernel. The replayed literal signed\n"
        "coefficients and raw packed positions are included as evidence data.\n"
        "A separate literal gcd-one pair certificate is emitted; it does not\n"
        "restate the full vector support or multiply every raw column.\n"
        f"Pinned tape replay used {len(adds)} additions, 9954 residuals and\n"
        f"{len(q)} nonzero including row four; full replay gcd = {math.gcd(*coeff)}.\n",
        encoding="ascii")
    # Large closed numeral predicates can make decide +kernel expensive; this
    # allows measurement without silently turning them into successful proofs.
    (root / "Core.lean").write_text(
        BOUNDED_CORE.replace("namespace K28PrimitiveBounded", "set_option maxRecDepth 16000\nnamespace K28PrimitiveBounded", 1), encoding="utf-8")
    (root / "Coefficients.txt").write_text(
        "\n".join(f"{r} {q[r]}" for r in sorted(q)) + "\n", encoding="ascii")
    # Emit both malformed tests after the real pointer checks of a positive column.
    for c in range(args.column_start, args.column_start + width):
        text = ["import Core\n\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 16000\n\nnamespace K28PrimitiveBounded\n",
                f"namespace Column{c:05d}\n",
                f"private def d : Int := {d}\n",
                f"private def c : Nat := {c}\n",
                "private def terms : List Term := [\n"]
        terms = []
        for r, (slot, entries) in rows.items():
            if r == R4:
                continue
            for position, (j, v) in enumerate(entries):
                if j == c:
                    position, field = position_by_row[r][c]
                    assert field == 2 * abs(v) + (v < 0)
                    terms.append((r, position, keep[c], field, q[r], q[r]*v))
        text.extend(f"  ⟨{r},{p},{raw},{field},{lean_int(coef)},{lean_int(val)}⟩,\n"
                    for r,p,raw,field,coef,val in terms)
        assert terms, f"uncompiled counterexample: empty bounded column {c}"
        text.extend(["]\n", f"private theorem check : blockOK c terms d = true := by decide +kernel\n",
                     "theorem real_signed_relation := bounded_matrix_product check\n",
                     "private def badPointer : Term := {malformedProbe with row := 149155}\n",
                     "example : blockOK 0 [badPointer] 0 = false := by decide +kernel\n",
                     # The actual head value mutation exercises signed rejection.
                      "private def badValueList (t : Term) (tail : List Term) : List Term := {t with value := t.value + 1} :: tail\n",
                     "private def badFirstValue : List Term := match terms with | [] => [] | t :: rest => badValueList t rest\n",
                      "example : blockOK c badFirstValue d = false := by decide\n",
                     "#print axioms real_signed_relation\n",
                     f"end Column{c:05d}\n",
                     "end K28PrimitiveBounded\n"])
        text.append("#print axioms K28PrimitiveBounded.bounded_matrix_product\n")
        text.append("#print axioms K28PrimitiveBounded.block_sum\n")
        (root / f"Column{c:05d}.lean").write_text("".join(text), encoding="utf-8")
        print(f"BOUNDED_COLUMN {c} terms={len(terms)} raw={keep[c]} file={root / f'Column{c:05d}.lean'}", flush=True)
    print(f"BOUNDED_DATA determinant_decimal_digits={len(str(d))} columns={width} root={root} SECONDS={time.perf_counter()-start:.3f}", flush=True)
    (root / "Verify.ps1").write_text(BOUNDED_VERIFY, encoding="utf-8", newline="\n")
    return root


BOUNDED_VERIFY = r'''param([ValidateRange(1,2)][int]$Workers = 1)
$ErrorActionPreference = "Stop"
$root = (Resolve-Path -LiteralPath $PSScriptRoot).Path
$lake = "C:\Users\centa\.elan\bin\lake.exe"
$lean = "C:\Users\centa\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe"
$env:LEAN_PATH = "$root" + [IO.Path]::PathSeparator + (& $lake env printenv LEAN_PATH)
$env:LEAN_NUM_THREADS = "1"
$watch = [Diagnostics.Stopwatch]::StartNew()
& $lean -j 1 -s 65536 --root $root -o "$root\Core.olean" "$root\Core.lean"
if($LASTEXITCODE -ne 0){throw "CORE_RC=$LASTEXITCODE"}
$columns = [System.Collections.Generic.List[string]]::new()
if(Test-Path -LiteralPath "$root\GcdCertificate.lean"){$columns.Add("GcdCertificate")}
foreach($file in Get-ChildItem -LiteralPath $root -Filter "Column*.lean" -File){
  $columns.Add([IO.Path]::GetFileNameWithoutExtension($file.Name))
}
foreach($module in $columns){
  & $lean -j $Workers -s 65536 --root $root -o "$root\$module.olean" "$root\$module.lean"
  if($LASTEXITCODE -ne 0){throw "COLUMN_RC=$LASTEXITCODE MODULE=$module"}
  "COLUMN_RC=0 MODULE=$module SECONDS=$([math]::Round($watch.Elapsed.TotalSeconds,3))"
}
"BOUNDED_REAL_RC=0 SECONDS=$([math]::Round($watch.Elapsed.TotalSeconds,3)) MODULES=$($columns.Count)"
'''



def cmd_self_test(args):
    root = mapped(args.out, Path(args.prefix)) / "model"
    root.mkdir(parents=True, exist_ok=True)
    (root / "Core.lean").write_text("import FullData.Matrix\n" + SUPPORT + PACKED[:-1] + INFRA, encoding="utf-8")
    (root / "Support.lean").write_text(
        "import FullData.Matrix\n" + SUPPORT.replace("private ", "") + PACKED,
        encoding="utf-8")
    (root / "Trees.lean").write_text("import FullData.Matrix\n" + TREES, encoding="utf-8")
    (root / "SmallModel.lean").write_text(SMALL_MODEL, encoding="utf-8")
    (root / "Verify.ps1").write_text(r'''# Pinned Windows Lean, no WSL or native_decide.
[CmdletBinding()] param([ValidateRange(1,2)][int]$Workers = 1)
if($Workers -ne 1){throw "The small model is a single bounded job."}
$ErrorActionPreference = "Stop"
$root = (Resolve-Path -LiteralPath $PSScriptRoot).Path
$lake = "C:\Users\centa\.elan\bin\lake.exe"
$lean = "C:\Users\centa\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe"
$env:LEAN_PATH = "$root" + [IO.Path]::PathSeparator + (& $lake env printenv LEAN_PATH)
$env:LEAN_NUM_THREADS = "1"
$sw = [Diagnostics.Stopwatch]::StartNew()
$dependency = Join-Path $root "Support.olean"
if(-not(Test-Path -LiteralPath $dependency -PathType Leaf)){
  & $lean -j 1 -s 65536 --root $root -o $dependency (Join-Path $root "Support.lean")
  if($LASTEXITCODE -ne 0){throw "SUPPORT_LEAN_RC=$LASTEXITCODE"}
}
& $lean -j 1 -s 65536 --root $root -o (Join-Path $root "SmallModel.olean") (Join-Path $root "SmallModel.lean")
if($LASTEXITCODE -ne 0){throw "SMALL_MODEL_LEAN_RC=$LASTEXITCODE"}
"SMALL_MODEL_RC=0 SECONDS=$([math]::Round($sw.Elapsed.TotalSeconds,3))"
''', encoding="utf-8", newline="\n")
    print(f"SMALL_MODEL_EMITTED root={root}")


def full(args):
    d, selected, coeff, per_row, per_col, source_nnz, active_nnz = reconstruct_relation(args)
    export_full(args, d, selected, coeff, per_row, per_col, source_nnz, active_nnz)
    print(f"DATA_RECONSTRUCTED_OK determinant_digits={len(str(d))} "
          "remaining=column emit / theorem check", flush=True)


MOD_FOUR_SOURCE = Path(__file__).resolve().parents[4] / ".lake/k28-fast-four-full-c6ab1182bb424df5bd27520979fc8bef/src"


def emit_modfour_snapshot(src: Path, out: Path) -> None:
    """Emit a conservative snapshot of the local literal mod-four certificate.

    Each heavy column becomes a kernel-decidable check of its checked
    support/entry representation, followed by the existing soundness bridge.
    This avoids elaborating a second very large join expression merely to
    establish the same proposition after all the leaf computations finished.
    The signed rows, literal row payload, positions, weights and public matrix
    remain unchanged.  ``by decide +kernel`` is not ``native_decide``.
    """
    src, out = src.resolve(), out.resolve()
    allowed = (Path(__file__).resolve().parents[4] / ".scratch/agents/agent2-private").resolve()
    if out == allowed or allowed not in out.parents:
        raise ValueError("mod-four output must be a fresh agent2 private root")
    if out.exists() and any(out.iterdir()):
        raise FileExistsError(f"refuse to overwrite nonempty output {out}")
    dst = out / "src"
    needed = [src / "K28FastLiteral.lean", src / "K28ModFourCertificate.lean",
              src / "K28ModFourManagement.lean"]
    needed += sorted((src / "K28FourData").glob("Row*.lean"))
    needed += sorted((src / "K28FourData").glob("Col*.lean"))
    needed += sorted((src / "K28FourData").glob("Weights.lean"))
    needed += sorted((src / "K28FourData").glob("Columns.lean"))
    assert len(needed) == 280, len(needed)
    heavy_re = re.compile(
        r"private theorem C(?P<c>\d+)all[^\n]*\n(?P<body>.*?)"
        r"(?=theorem allCol(?P<module>\d{3}) )", re.S)
    receipts = []
    for path in needed:
        text = path.read_text(encoding="utf-8")
        rel = path.relative_to(src)
        if path.name.startswith("Col") and "private theorem C" in text:
            def replace(m: re.Match) -> str:
                c = int(m["c"])
                module = int(m["module"])
                assert module == c, (path, c)
                # C<count>all is the sole heavy proposition in each file.
                count = int(re.search(r"\) \([^)]*\) (\d+) = true := by",
                              m["body"].splitlines()[0]).group(1))
                return (f"private theorem fastC{c} : CheckedWindow\n"
                        f"    (directColumnOKWith K28FastLiteral.rowCode weights positions wanted)\n"
                        f"    (fun j => (positions j).length) {c} 1 {count} := by decide +kernel\n\n"
                        f"theorem C{c} (hrows : RowsOK) : CheckedWindow "
                        f"(columnOK weights column wanted) (fun j => (column j).length) "
                        f"{c} 1 {count} :=\n"
                        f"  directWindowWith_sound K28FastLiteral.rowCode_eq hrows fastC{c}\n\n")
            text, n = heavy_re.subn(replace, text)
            if n != 1:
                raise ValueError(f"Expected one heavy column in {path}, got {n}")
            if "pieceOK_join" in text:
                raise ValueError(f"unreplaced generated join remains in {path}")
            text = re.sub(r"(?m)^import K28FourData\.Piece.*\n", "", text)
            text = text.replace("set_option maxRecDepth 30000", "set_option maxRecDepth 20000")
        elif path.name == "K28ModFourManagement.lean":
            text = text.replace("K28ModFourCertificate.literal_product",
                                "K28FourData.literal_product")
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        target = dst / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8", newline="\n")
        receipts.append(f"{rel.as_posix()} sha256={digest} generated_sha256={hashlib.sha256(text.encode()).hexdigest()}")
    (out / "INPUTS.txt").write_text(
        "Local-only literal mod-four source snapshot. No WSL or native_decide.\n"
        f"source={src}\n" + "\n".join(receipts) + "\n", encoding="utf-8", newline="\n")
    print(f"MOD_FOUR_EMITTED sources={len(needed)} root={out}", flush=True)


MODFOUR_BUILD = r'''# Run this script in a fresh pwsh, using ordinary Windows Lean only.
[CmdletBinding()]
param([ValidateSet("Certificate", "Management", "Column1")][string]$Target = "Management",
      [ValidateRange(1, 2)][int]$Workers = 1,
      [switch]$NoBuild)
Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"
$root = (Resolve-Path -LiteralPath $PSScriptRoot).Path
$repo = (Resolve-Path -LiteralPath "$PSScriptRoot\..\..").Path
$src = "$root\src"
$objectRoot = "$root\objects"
$build = "$root\build"
$database = "$root\source.sha256.txt"
New-Item -ItemType Directory -Path $objectRoot,$build -Force | Out-Null
$lake = "C:\Users\centa\.elan\bin\lake.exe"
$lean = "C:\Users\centa\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe"
if(-not(Test-Path -LiteralPath $lean -PathType Leaf)){throw "Pinned Lean not found: $lean"}
if(-not(& $lean --version | Select-Object -First 1).StartsWith("Lean (version 4.36.0")){throw "Wrong Lean version"}
# Every imported generated symbol has to resolve to this exact snapshot,
# never to a public or arbitrary pre-existing mixed build.
$public = & $lake env printenv LEAN_PATH
$sep = [IO.Path]::PathSeparator
$ds = [IO.Path]::DirectorySeparatorChar
$buildPath = "$build$sep$public"
$sealedPath = "$objectRoot$sep$public"
Remove-Item -LiteralPath "$root\failed.txt" -ErrorAction SilentlyContinue
$env:LEAN_PATH = $buildPath
$env:LEAN_BUILD_PATH = $build
$env:LEAN_NUM_THREADS = "1"
Get-ChildItem -LiteralPath $src -Recurse -Filter *.lean -File | ForEach-Object {
  if((Select-String -LiteralPath $_.FullName -Pattern '\bsorry\b|native_decide|axiom ' -AllMatches)){
    throw "Unapproved escape in generated proof source: $($_.FullName)"
  }
}
# Build directly with one module per process.  No grader harness, shell,
# WSL, runtime verifier, or arbitrary working-directory substitution.
function Invoke-LeanModule([string]$module) {
  $out = Join-Path $build ($module.Replace(".", "\") + ".olean")
  New-Item -ItemType Directory -Path (Split-Path -Parent $out) -Force | Out-Null
  $tmp = "$out.tmp.$PID.olean"
  $sw = [Diagnostics.Stopwatch]::StartNew()
  & $lean -j 1 -s 65536 --root $src -o $tmp (Join-Path $src ($module.Replace(".", "\") + ".lean"))
  $rc = $LASTEXITCODE
  if($rc -ne 0){throw "LEAN_RC=$rc MODULE=$module ELAPSED_SEC=$($sw.Elapsed.TotalSeconds)"}
  Move-Item -LiteralPath $tmp -Destination $out -Force
  "LEAN_RC=0 MODULE=$module ELAPSED_SEC=$([math]::Round($sw.Elapsed.TotalSeconds,3))"
}
trap {
  # Trap is intentionally before any phase attribution or final checking.
  $safeMessage = ($_ | Out-String).Replace("\","/") -replace "`r|`n", "; "
  Set-Content -LiteralPath "$root\failed.txt" -Value $safeMessage -Encoding utf8NoBOM
  if(Get-Variable -Name active -ErrorAction SilentlyContinue){
    Get-Job | Where-Object {$_.Name -in $active.Name} | Stop-Job
  }
  throw
}
if(-not $NoBuild){
  $desired = @{}
  $sources = @{}
  $files = Get-ChildItem -LiteralPath $src -Recurse -Filter *.lean -File
  # Restore only explicitly source-matched objects; no public fallback object
  # and no intermediate .olean is ever present in the final-check header.
  Get-ChildItem -LiteralPath $objectRoot -Recurse -Filter *.olean -File | ForEach-Object {
    $rel = $_.FullName.Substring($objectRoot.Length + 1)
    $shaPath = $_.FullName.Replace(".olean", ".source.sha256")
    $srcFile = Join-Path $src ($rel.Replace(".olean", ".lean"))
    if((Test-Path -LiteralPath $shaPath -PathType Leaf) -and
       ((Get-Content -LiteralPath $shaPath -Raw).Trim() -eq
        (Get-FileHash -LiteralPath $srcFile -Algorithm SHA256).Hash)){
      $dest = Join-Path $build $rel
      New-Item -ItemType Directory -Path (Split-Path -Parent $dest) -Force | Out-Null
      Move-Item -LiteralPath $_.FullName -Destination $dest -Force
    }
  }
  foreach($file in $files){
    $rel = $file.FullName.Substring($src.Length + 1)
    $module = $rel.Replace("\", ".")
    $module = $module.Substring(0, $module.Length - 5)
    $sha = (Get-FileHash -LiteralPath $file.FullName -Algorithm SHA256).Hash
    $desired[$module] = $sha
    $sources[$module] = $rel.Replace("\","/")
    $old = Join-Path $build ($module.Replace(".", "\") + ".olean")
    $side = "$old.source.sha256"
    if((Test-Path -LiteralPath $old -PathType Leaf) -and
       ((Test-Path -LiteralPath $side -PathType Leaf) -ne $true -or
        ((Get-Content -LiteralPath $side -Raw).Trim() -ne $sha))){
      # A missing/stale sidecar is never trusted and is not silently imported.
      throw "Untrusted stale/missing-sidecar object: $old; delete the private build/object roots explicitly before retrying."
    }
  }
  Set-Content -LiteralPath $database -Encoding utf8NoBOM -NoNewline -Value (
    ($sources.GetEnumerator() | ForEach-Object {
      "$($_.Value) module=$($_.Key) sha256=$($desired[$_.Key])"
    } | Sort-Object | Out-String))
  $active = @()
  function Collect-Workers {
    foreach($job in @($active | Where-Object {$_.State -ne "Running"})){
      Receive-Job -Job $job
      if($job.State -ne "Completed" -or $job.ChildJobs[0].Error.Count -ne 0){
        throw "Worker failed: $($job.Name); $($job.ChildJobs[0].Error | Out-String)"
      }
      Remove-Job -Id $job.Id -Force -ErrorAction SilentlyContinue
    }
    $script:active = @($active | Where-Object {$_.State -eq "Running"})
  }
  function Schedule-LeanModule([string]$module){
    if($Workers -eq 1){Invoke-LeanModule $module; return}
    $out = Join-Path $build ($module.Replace(".", "\") + ".olean")
    New-Item -ItemType Directory -Path (Split-Path -Parent $out) -Force | Out-Null
    $job = Start-Job -Name $module -ScriptBlock {
      param($src, $module, $out, $lean, $hash)
      $env:LEAN_NUM_THREADS = "1"
      $tmp = "$out.tmp.$PID.olean"
      $sw = [Diagnostics.Stopwatch]::StartNew()
      & $lean -j 1 -s 65536 --root $src -o $tmp (Join-Path $src ($module.Replace(".", "\") + ".lean"))
      if($LASTEXITCODE -ne 0){throw "LEAN_RC=$LASTEXITCODE MODULE=$module ELAPSED_SEC=$($sw.Elapsed.TotalSeconds)"}
      Move-Item -LiteralPath $tmp -Destination $out -Force
      $final = "$out.source.sha256"
      $digest = Get-FileHash -LiteralPath (Join-Path $src ($module.Replace(".", "\") + ".lean")) -Algorithm SHA256
      if($digest.Hash -ne $hash){throw "SOURCE_CHANGED_DURING_BUILD MODULE=$module BEFORE=$hash AFTER=$($digest.Hash)"}
      Set-Content -LiteralPath $final -Value $hash -Encoding ascii -NoNewline
      "LEAN_RC=0 MODULE=$module ELAPSED_SEC=$([math]::Round($sw.Elapsed.TotalSeconds,3)) SHA256=$hash"
    } -ArgumentList $src,$module,$out,$lean,$desired[$module]
    $script:active = @($active) + @($job)
    if($script:active.Count -ge $Workers){Wait-Job -Job $script:active -Any | Out-Null; Collect-Workers}
  }
  try {
    # Existing .source.sha256 sidecars make resume safe without importing
    # opaque build receipts. Missing/stale sidecars are always rebuilt.
    $queue = [Collections.Generic.List[string]]::new()
    $importedBy = @{}
    foreach($entry in $desired.GetEnumerator()){
      $file = Join-Path $src ($entry.Key.Replace(".", "\") + ".lean")
      $importedBy[$entry.Key] = @(
        Select-String -LiteralPath $file -Pattern '^import ([A-Za-z0-9_.]+)' |
          ForEach-Object {$_.Matches[0].Groups[1].Value} |
          Where-Object {$desired.ContainsKey($_)}
      )
    }
    # Depth-first numbering is free of side effects: no Lean job is started
    # by this pass. Independent nodes are then genuinely schedulable together.
    $ordered = [Collections.Generic.List[string]]::new()
    $visiting = [Collections.Generic.HashSet[string]]::new()
    $seen = [Collections.Generic.HashSet[string]]::new()
    function Number-Dependencies([string]$module){
      if($seen.Contains($module)){return}
      if(-not $visiting.Add($module)){throw "Generated import cycle at $module"}
      foreach($dep in $importedBy[$module]){Number-Dependencies $dep}
      $null = $ordered.Add($module)
      $null = $visiting.Remove($module)
      $null = $seen.Add($module)
    }
    if($Target -eq "Column1"){Number-Dependencies "K28FourData.Col001"}
    else {Number-Dependencies "K28ModFour$Target"}
    # Compute transitive prerequisites once, before scheduling.
    $prereqs = @{}
    function Get-Prerequisites([string]$module){
      if($prereqs.ContainsKey($module)){return $prereqs[$module]}
      $set = [Collections.Generic.HashSet[string]]::new()
      foreach($dep in $importedBy[$module]){
        if($ordered.Contains($dep)){
          $null = $set.Add($dep)
          foreach($ancestor in (Get-Prerequisites $dep)){$null = $set.Add($ancestor)}
        }
      }
      $prereqs[$module] = $set
      return $set
    }
    $pending = [Collections.Generic.HashSet[string]]::new()
    foreach($module in $ordered){$null = $pending.Add($module); Get-Prerequisites $module}
    function Study-Module([string]$module){
      if(-not $pending.Contains($module)){return}
      $olean = Join-Path $build ($module.Replace(".", "\") + ".olean")
      $side = "$olean.source.sha256"
      $valid = (Test-Path -LiteralPath $olean -PathType Leaf) -and
        (Test-Path -LiteralPath $side -PathType Leaf) -and
        ((Get-Content -LiteralPath $side -Raw).Trim() -eq $desired[$module])
      if(-not $valid){
        Schedule-LeanModule $module
        if($Workers -eq 1){
          Set-Content -LiteralPath $side -Value $desired[$module] -Encoding ascii -NoNewline
        }
      }
      $queue.Add($module)
    }
    while($pending.Count -ne 0){
      $progress = $false
      foreach($module in @($ordered)){
        if(-not $pending.Contains($module)){continue}
        $ready = $true
        foreach($dep in $prereqs[$module]){
          $object = Join-Path $build ($dep.Replace(".", "\") + ".olean")
          $side = "$object.source.sha256"
          if(-not(Test-Path -LiteralPath $object -PathType Leaf) -or
             -not(Test-Path -LiteralPath $side -PathType Leaf) -or
             ((Get-Content -LiteralPath $side -Raw).Trim() -ne $desired[$dep])){
            $ready = $false; break
          }
        }
        if($ready){
          Study-Module $module
          $null = $pending.Remove($module)
          $progress = $true
        }
      }
      if($pending.Count -eq 0){break}
      if($active.Count -ne 0){
        Wait-Job -Job $active -Any | Out-Null; Collect-Workers
      }elseif(-not $progress){
        throw "Dependency scheduler stalled with $($pending.Count) pending modules."
      }
    }
    if($active.Count -ne 0){Wait-Job -Job $active | Out-Null; Collect-Workers}
  } finally {
    if($active.Count -ne 0){Wait-Job -Job $active | Out-Null; Collect-Workers}
    $objects = [Collections.Generic.List[string]]::new()
    Get-ChildItem -LiteralPath $build -Recurse -Filter *.olean -File | ForEach-Object {
      $rel = $_.FullName.Substring($build.Length + 1)
      $record = Join-Path $objectRoot $rel
      New-Item -ItemType Directory -Path (Split-Path -Parent $record) -Force | Out-Null
      Move-Item -LiteralPath $_.FullName -Destination $record -Force
      Move-Item -LiteralPath "$($_.FullName).source.sha256" -Destination "$record.source.sha256" -Force
      $objects.Add($rel)
    }
    # Failure receipts are emitted only by the outer trap, not by cleanup
    # after a perfectly successful build.
    Set-Content -LiteralPath "$objectRoot\modules.txt" -Encoding utf8NoBOM -NoNewline -Value (
      ($objects | ForEach-Object { $_.Replace("\",".").Substring(0, $_.Length - 6) } | Sort-Object | Out-String))
  }
}
if(Test-Path -LiteralPath "$root\failed.txt"){throw "No certificate: the build phase failed."}
$manifest = @{}
Get-Content -LiteralPath $database | ForEach-Object {
  if($_ -notmatch '^([^ ]+) module=([A-Za-z0-9_.]+) sha256=([0-9A-Fa-f]+)$'){
    throw "Malformed source manifest: $_"
  }
  $manifest[$Matches[2]] = @{rel=$Matches[1]; sha=$Matches[3]}
}
foreach($entry in $manifest.GetEnumerator()){
  if((Get-FileHash -LiteralPath (Join-Path $src $entry.Value.rel) -Algorithm SHA256).Hash -ne $entry.Value.sha){
    throw "Source changed before final import check: $($entry.Key)"
  }
  if($Target -eq "Certificate" -and $entry.Key -eq "K28ModFourCertificate"){
    $required = @($manifest.Keys)
    $objects = @(Get-Content -LiteralPath "$objectRoot\modules.txt")
    if(Compare-Object $required $objects){throw "Sealed object/module set differs from snapshot"}
  }
}
# A separate process resolves imports as module names, never as local paths.
# The explicit object root contains no source or generated Piece modules.
$env:LEAN_PATH = $sealedPath
$check = Join-Path $objectRoot "$Target.lean"
$statements = if($Target -eq "Column1"){
  "import K28FourData.Col001`nnamespace Elkies28.K28FourData`n#print axioms C1`nend Elkies28.K28FourData`n"
}elseif($Target -eq "Certificate"){
  "import K28ModFourCertificate`n#print axioms Elkies28.K28FourData.packed_literal_modFour`n"
}else{
  @"
import K28ModFourManagement
open Elkies28.K28FourData Elkies28.K28ModFourManagement
#print axioms literal_product
#print axioms literal_checked
#print axioms literal_separates
#print axioms finite_literal_row_quotient
#print axioms literal_right_kernel_eq_bot
#print axioms literal_rational_rank
#print axioms literal_twoPrimary_exp_two
"@
}
Set-Content -LiteralPath $check -Encoding utf8NoBOM -Value $statements
$sw = [Diagnostics.Stopwatch]::StartNew()
$diagnostics = @(& $lean -j 1 -s 65536 --root $objectRoot $check 2>&1)
$rc = $LASTEXITCODE
$diagnostics | Set-Content -LiteralPath "$objectRoot\$Target.axioms.txt" -Encoding utf8NoBOM
$diagnostics | ForEach-Object {$_}
if($rc -ne 0){throw "FINAL_RC=$rc TARGET=$Target"}
if("$diagnostics" -match 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'){throw "Forbidden axiom reported"}
"FINAL_RC=0 TARGET=$Target SECONDS=$([math]::Round($sw.Elapsed.TotalSeconds,3)) no WSL, no native_decide, no sorry"
'''


def emit_modfour_script(out: Path) -> None:
    (out.resolve() / "Build.ps1").write_text(
        MODFOUR_BUILD, encoding="utf-8", newline="\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--matrix", default=str(DEFAULT_ROOT / "k28-bockstein/solve.BHSrpdLi/source.sparse"))
    p.add_argument("--rows-file", default=str(DEFAULT_ROOT / "k28-index-compute/v2minor.ids"))
    p.add_argument("--ops", default=str(DEFAULT_ROOT / "k28-index-compute/inact64.ops"))
    p.add_argument("--cert", default=str(DEFAULT_ROOT / "k28-index-compute/dixon-extra4-full.cert"))
    p.add_argument("--projection", type=Path,
                   default=Path(__file__).resolve().parents[4] / "proof/FullData/Projection.lean")
    p.add_argument("--prefix", default=str(DEFAULT_ROOT.parent))
    p.add_argument("--out", default=str(DEFAULT_OUT))
    p.add_argument("--mod-four-source", type=Path, default=MOD_FOUR_SOURCE)
    p.add_argument("--mod-four-out", type=Path,
                   default=Path(__file__).resolve().parents[4]
                   / ".scratch/agents/agent2-private/modfour-02")
    p.add_argument("--force", action="store_true")
    p.add_argument("--yes", action="store_true")
    sub = p.add_subparsers(dest="command", required=True)
    sub.add_parser("self-test")
    sub.add_parser("full")
    sub.add_parser("emit-modfour")
    bounded = sub.add_parser("bounded", help="Emit actual data for a few real columns, NOT the full theorem")
    bounded.add_argument("--columns", type=int, default=1)
    bounded.add_argument("--column-start", type=int, default=0)
    a = p.parse_args()
    if a.command == "emit-modfour":
        emit_modfour_snapshot(a.mod_four_source, a.mod_four_out)
        emit_modfour_script(a.mod_four_out)
    elif a.command == "bounded":
        if not 0 <= a.columns <= COLS:
            raise ValueError("--columns must be 0..92638")
        emit_bounded(a)
    elif a.command == "self-test":
        cmd_self_test(a)
    else:
        full(a)


if __name__ == "__main__":
    main()
