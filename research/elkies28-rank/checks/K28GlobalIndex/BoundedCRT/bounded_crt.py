#!/usr/bin/env python3
"""Exact modular bounded-Q review using two actual 30-bit FLINT receipts.

This checks receipt syntax, native determinant/LU scalar agreement, the full
K28PRIMITIVE1 labels/integral Bezout, two exact signed ratio residues, CRT,
and an externally supplied strict integer bound. It does not derive that
bound from small residues, recover an integer determinant, or prove cardinality
or an ideal class number. Only stdlib Python is required for verification.

`--fresh-native` recompiles/runs the linked public source; unlike cache mode it
needs newly named receipt filenames and genuine core+labels+runtime arguments.
`--verify-current-literal` separately replays cB=dA[4] on all 92638 columns
of the CURRENT packed FullData through LiteralAllColumns.verify, not through
an inferred selected/minor path or a hardcoded source-specific row guess.
"""
from __future__ import annotations
import argparse
import datetime
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
INTEGER = re.compile(r"(?:0|-?[1-9][0-9]*)\Z")
N, CORE = 92638, 15746
PRIMES = (1000000007, 1000000009)
KEYS = ("prime", "threads", "flint_threads", "flint_version", "core_dimension",
        "original_matrix_nonzeros", "algorithm", "core_det_mod_prime",
        "independent_lu_det_mod_prime", "relative_sign", "selected_det_mod_prime",
        "rank_mod_prime", "cpu_seconds_builtin", "cpu_seconds_lu", "STATUS")


def require(ok: bool, why: str) -> None:
    if not ok: raise ValueError(why)


def integer(s: str) -> int:
    require(INTEGER.fullmatch(s) is not None, f"noncanonical integer: {s[:80]}")
    return int(s)


def open_input(path: Path) -> Path:
    require(path.is_file(), f"not an actual input file: {path}")
    return path.resolve(strict=True)


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for b in iter(lambda: f.read(1 << 22), b""): h.update(b)
    return h.hexdigest()


def receipt(path: Path, expected_prime: int, threads: int) -> dict:
    """The 16-line format, checked in order (never field-name based lookup)."""
    raw = path.read_bytes()
    require(raw.endswith(b"\n") and b"\r" not in raw, f"receipt needs ASCII/LF: {path}")
    lines = raw.decode("ascii").splitlines()
    require(len(lines) == 16 and lines[0] == "K28_SELECTED_MODDET1", "wrong receipt schema")
    f = {}
    for line, key in zip(lines[1:], KEYS):
        tok = line.split(" ")
        require(len(tok) == 2 and tok[0] == key, f"wrong receipt field: {line}")
        f[key] = tok[1]
    require(f["algorithm"] == "nmod_mat_det_plus_classical_lu", "wrong dual native algorithm")
    require(f["flint_version"] == "3.6.0", "unverified ABI version")
    require(f["threads"] == f["flint_threads"] == str(threads), "wrong thread budget")
    require(f["STATUS"] == "exact_modular_nonzero_candidate_only_no_integer_determinant", "not modular only")
    p = integer(f["prime"])
    require(p == expected_prime and p in PRIMES, "wrong/unaccepted prime")
    require(all(p % x for x in range(2, math.isqrt(p) + 1)), "composite modulus")
    dim = integer(f["core_dimension"]); nnz = integer(f["original_matrix_nonzeros"])
    rank = integer(f["rank_mod_prime"])
    require(dim == rank == CORE and nnz == 11987260, "wrong core dimension/rank/nnz")
    require(integer(f["relative_sign"]) == -1, "wrong selected-minor orientation")
    c, lu, b = (integer(f[k]) for k in ("core_det_mod_prime", "independent_lu_det_mod_prime",
                                      "selected_det_mod_prime"))
    require(0 < c < p and c == lu and b == (-c) % p, "det / LU / selected-sign disagree")
    for k in ("cpu_seconds_builtin", "cpu_seconds_lu"):
        require(re.fullmatch(r"[0-9]+\.[0-9]{6}", f[k]) is not None, "bad time format")
    return {"path": str(path), "sha256": digest(path), "prime": p,
            "det_core": c, "det_selected_B": b, "rank": rank,
            "fresh_native_execution": False}


def row_ids(path: Path) -> list[int]:
    require(path.is_file(), f"not an input row-id file: {path}")
    with path.open("r", encoding="ascii", newline="") as f:
        header = f.readline().split()
        require(header == ["K28ROWS1", "149155", "92638", "92638"], "wrong row-id header")
        ids = []
        for line in f:
            tok = line.split()
            require(len(tok) == 1, "noncanonical row-id file")
            ids.append(integer(tok[0]))
    require(len(ids) == N and all(x < y for x, y in zip(ids, ids[1:])), "not increasing selected row IDs")
    require(0 <= ids[0] <= ids[-1] < 149155 and 4 not in ids, "wrong original row range/excluded row")
    return ids


def primitive(path: Path, ids: list[int], verify_bezout: bool = True,
              verify_gcd: bool = True) -> tuple[int, dict[int, int], int | None]:
    """Strict K28PRIMITIVE1 file parser; slot is index in *all* 92638 rows.

    The raw original-A row id is not the slot. No assumption that nonzero
    coefficients cover the active 15746 core labels, nor a guessed smaller list.
    """
    c: dict[int, int] = {}
    with path.open("r", encoding="ascii", newline="") as f:
        for expected in ("K28PRIMITIVE1", "selected_rows 92638", "excluded_row 4"):
            require(f.readline().rstrip("\n") == expected, "bad primitive prefix")
        require(f.readline().startswith("denominator "), "missing denominator")
        f.seek(0)
        for _ in range(3): f.readline()
        words = f.readline().split()
        require(len(words) == 2 and words[0] == "denominator", "bad denominator line")
        d = integer(words[1])
        words = f.readline().split()
        require(len(words) == 2 and words[0] == "nonzero_coefficients", "missing coefficient count")
        nc = integer(words[1]); require(nc > 0 and d > 0, "bad coefficient count/d")
        previous = -1
        for _ in range(nc):
            fields = f.readline().split()
            require(len(fields) == 4 and fields[0] == "coefficient", "bad coefficient line")
            slot, original, x = map(integer, fields[1:])
            require(previous < slot < N and (not ids or original == ids[slot]) and x != 0,
                    "bad slot/original raw row id/nonzero coefficient")
            c[slot] = x; previous = slot
        words = f.readline().split()
        require(len(words) == 2 and words[0] == "bezout_u", "bad Bezout u")
        u = integer(words[1])
        words = f.readline().split()
        require(len(words) == 2 and words[0] == "nonzero_bezout_coefficients", "bad Bezout count")
        nv = integer(words[1]); require(nv >= 0, "negative Bezout count")
        terms, prev = [], -1
        for _ in range(nv):
            fields = f.readline().split()
            require(len(fields) == 3 and fields[0] == "bezout_coefficient", "bad Bezout line")
            slot, v = map(integer, fields[1:])
            require(prev < slot < N and c.get(slot, 0) != 0 and v != 0, "invalid Bezout coefficient")
            terms.append(v * c[slot]); prev = slot
        if verify_bezout: require(u*d + sum(terms) == 1, "full integral Bezout identity fails")
        if verify_gcd: require(math.gcd(d, *c.values()) == 1, "primitive GCD fails")
        expected = ("IDENTITY u*d + sum_j(v_j*c_j) = 1",
                    "RELATION -d*A[4] + sum_j(c_j*selected_row_j) = 0")
        require(tuple(f.readline().rstrip("\n") for _ in expected) == expected, "wrong terminal relation")
        require(f.read() == "", "trailing primitive content")
    return d, c, u


def exact_positive_q_from_residues(r0: int, r1: int, bound: int) -> tuple[int, int]:
    """Given signed detB/d residues, unique Q>0 in (0,bound), not q addition."""
    p, q = PRIMES
    require(0 <= r0 < p and 0 <= r1 < q and bound > 0, "invalid residue/bound inputs")
    # CRT for signed det(B)/d, then explicitly negate to Q=|det(B)|/d.
    # An independent small intervals check below rejects loss of strictness.
    M = p*q
    centered = (r0 + p*((r1-r0)*pow(p,-1,q) % q)) % M
    signed = centered if 2*centered <= M else centered-M
    require(-bound < signed < 0, "lying outside the external signed strict interval")
    candidate = -signed
    require(0 < candidate < bound and
            candidate % p == (-r0)%p and candidate % q == (-r1)%q,
            "strict positive magnitude CRT mismatch")
    base = min(candidate%p, (-candidate)%p)
    require(sum(1 for x in range(base,bound,p)) == 1, "one prime did not isolate Q")
    # Do not reconstruct det(B), and do not use giant residue+two's complement
    # arithmetic as a substitute for the independent strict bound.
    return candidate, M


def exact_index_claim(q: int, d: int, receipts: list[dict], bound: int,
                      prime_residues: list[int], integral: bool) -> dict:
    require(0 < q < bound, "external strict Q interval rejected")
    require(q % (1 << 20) == 0, "2^20 divisibility rejected")
    require(integral, "index interpretation requires integer det(B)/d")
    return {"Q": q, "factor_2_power": 20, "remaining_odd_factor": q >> 20,
            "smaller_nonnegative_integer_strictly_divided_by_2_20": q//(1 << 20),
            "Q": q, "positive": q > 0, "external_bound": bound,
            "lower_divisibility_2^20_divides_Q": True,
            "receipt_determinant_and_ratio_residues": prime_residues,
            "primitive_denominator_mod_primes": [d % p for p in PRIMES],
            "integer_determinant_reconstructed": False,
            "full_V_over_R_index_or_class_number_claimed": False}


def register_receipt(path: Path, args: argparse.Namespace) -> dict:
    r = receipt(path, args.prime, args.threads)
    r["fresh_native_execution"] = True
    return r


def run_native(args: argparse.Namespace, raw: list[str | None]) -> None:
    """Creates a receipt only from an actual core + source + shared library."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("verified_public_native_helpers",
                                                  HERE.parent/"ExactMinor/replay.py")
    helpers = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helpers)
    compile_native = helpers.compile_native
    invoke = helpers.invoke
    # These options require an actual runtime/library; never a private binary.
    for k in ("runtime", "flint_include", "flint_library", "core", "core_map", "core_index"):
        require(getattr(args, k) is not None, f"--fresh-native requires --{k.replace('_','-')}")
    output = args.private_output.resolve()
    # One common compile cache within requested new directory, no fixed default exe.
    require(not output.exists() or output.is_dir(), "native output path collision")
    output.mkdir(exist_ok=True)
    args.native_exe = None
    exe = compile_native(args, output)
    runtime = args.runtime.resolve(strict=True)
    for prime, receipt_name in zip(args.produce_prime, raw):
        require(receipt_name is not None, "no real producer output path")
        target = Path(receipt_name).resolve()
        require(not target.exists(), f"refusing receipt overwrite: {target}")
        target.parent.mkdir(parents=True, exist_ok=True)
        cmd = [str(exe), str(args.core), str(args.core_map), str(args.core_index),
               str(prime), str(args.threads), "-1", str(target), "classical"]
        invoke(cmd, target.parent, f"native-p{prime}", runtime=runtime, threads=args.threads)


def parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--receipt-first", type=Path, required=True)
    p.add_argument("--receipt-second", type=Path, required=True)
    p.add_argument("--primitive", type=Path, required=True)
    p.add_argument("--row-ids", type=Path, help="K28ROWS1 ordered complete selected original IDs")
    p.add_argument("--strict-quotient-bound", type=int, required=True)
    p.add_argument("--q-is-integer-from-external-quotient-theorem", action="store_true")
    p.add_argument("--threads", type=int, choices=(1,2), default=2)
    p.add_argument("--private-output", type=Path)
    p.add_argument("--verify-current-literal", action="store_true")
    p.add_argument("--root", type=Path, default=ROOT)
    p.add_argument("--fresh-native", action="store_true")
    p.add_argument("--produce-prime", type=int,nargs="+", choices=PRIMES)
    for k in ("core", "core-map", "core-index", "native-exe", "runtime", "flint-include", "flint-library"):
        p.add_argument("--"+k, type=Path)
    return p


def main(argv: list[str] | None=None) -> int:
    args = parser().parse_args(argv)
    require(not sys.flags.optimize, "do not lose runtime checks under -O")
    require(args.strict_quotient_bound > 0, "external bound must be >0")
    out = args.private_output.resolve() if args.private_output else None
    if out is not None:
        require(not out.exists(), "verification output directory already exists")
        out.mkdir(parents=True)
    paths = [args.receipt_first, args.receipt_second]
    require(paths[0].resolve() != paths[1].resolve(), "same receipt supplied twice")
    for i, x in enumerate(paths):
        require(x.exists() != args.fresh_native, "receipt path exists XOR --fresh-native is required")
    if args.fresh_native:
        require(args.produce_prime == list(PRIMES), "native mode produces exact both primes in order")
        run_native(args, paths)
    r = [receipt(p, prime, args.threads) for p, prime in zip(paths, PRIMES)]
    for item in r: item["fresh_native_execution"] = args.fresh_native
    require((args.row_ids is None)==args.verify_current_literal,
            "specify actual K28ROWS1 --row-ids OR --verify-current-literal, not both or neither")
    ids = row_ids(args.row_ids) if args.row_ids else []
    if args.verify_current_literal:
        import importlib.util
        spec = importlib.util.spec_from_file_location("literal_current_all_columns",
                                                HERE.parent/"LiteralAllColumns/verify.py")
        literal = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(literal)
        packed = (args.root/"proof/K28SelectedRowLiteralData.lean").read_text(encoding="utf-8")
        words = [integer(x) for x in re.findall(r"^\s*\| \d+ => (\d+)$",packed,re.M)]
        require(len(words)==1448, "current packed IDs schema/size changed")
        ids = [(word>>(18*j)) & ((1<<18)-1) for word in words for j in range(64)][:N]
        require(len(ids)==N and ids==sorted(set(ids)) and ids[-1]==149154 and 4 not in ids,
                "current literal row labels are not a permutation/complete enumeration")
        literal.arithmetic(args.root.resolve(strict=True),args.primitive.resolve(strict=True))
    d, c, u = primitive(args.primitive, ids, verify_bezout=True, verify_gcd=True)
    ratio = [b["det_selected_B"] * pow(d, -1, p) % p for b, p in zip(r, PRIMES)]
    # Structural nonsingular minor -> unique rational coordinates of original
    # A4 in the B row basis establishes positivity/integrality of this augmented
    # index; record that external premise explicitly, never extract it from p.
    require(args.q_is_integer_from_external_quotient_theorem, "explicit integral external-augmented-index premise is required")
    q, M = exact_positive_q_from_residues(*ratio, args.strict_quotient_bound)
    index = exact_index_claim(q, d, r, args.strict_quotient_bound, ratio, True)
    if args.verify_current_literal:
        for item in r:
            item["current_literal_source_relationship"] = "all-column current packed source checked before result"
    result = {
        "status": "EXTERNAL_BOUNDED_TWO_PRIME_QUOTIENT_COMPLETE",
        "receipts_real_pair_NOT_determinant_recomputed_unless_fresh_native": r,
        "primitive_file": str(args.primitive),
        "primitive_sha256": digest(args.primitive),
        "primitive_and_integral_bezout_checked": bool(ids),
        "raw_original_row_IDs_checked": bool(ids),
        "full_current_packed_all_column_relation_checked": args.verify_current_literal,
        "complete_selected_rows_under_consideration": N,
        "primitive_nonzero_coefficients": len(c),
        "primitive_denominator_bit_length": d.bit_length(),
        "modulus": M,
        "prime_pair": list(PRIMES),
        "strict_interval_0_lt_Q_lt_bound_AND_integral_are_external_inputs": True,
        "integral_augmented_index_external_theorem": args.q_is_integer_from_external_quotient_theorem,
        "full_binary_quotient_surjection_2_pow_20_divides_V_over_R_is_external_input": True,
        "explicit_global_arithmetic_conclusion": "if external [V:L+L*A4]=Q and [V:R] divides Q and 2^20 divides [V:R], then [V:R] is a positive divisor of Q divisible by 2^20; more bounds on Q choose its integer value",
        "q_exact_bounded_external": index,
        "integer_determinant_reconstructed": False,
        "Lean_Nat_card_theorem_or_class_number_claimed": False,
        "independent_strict_dyadic_bound_expected_source": "K28TightBound/ExactProducts.jl with documented final exact BigInt comparison; NOT reproved by a residue receipt",
        "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    }
    if out is not None:
        with (out/"result.json").open("x",encoding="utf-8",newline="\n") as f:
            json.dump(result,f,indent=2); f.write("\n")
    else:
        print(json.dumps(result, indent=2))
    print("BOUNDED_CRT_Q=%d Q_DIVISIBLE_BY_2POW20=%s PRIME_PAIR=%s" % (q, index["lower_divisibility_2^20_divides_Q"], list(PRIMES)))
    print("NOT_LEAN_OR_CLASS_NUMERICAL_CERTIFICATE", flush=True)
    return 0


if __name__ == "__main__":
    try: raise SystemExit(main())
    except (OSError, ValueError, ImportError) as e:
        print("BOUNDED_CRT_REPLAY_ERROR: "+str(e), file=sys.stderr)
        raise SystemExit(1)
