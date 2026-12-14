"""Independent exact replay for bounded short-unit character searches.

No producer marker is trusted without recomputing the raw signed weights,
all finite-field roots, three raw coordinates, modular products, Euler
characters, and every projective class. No GP, BNF, or Lean stage is run.
The existing exact base character checker is run for primes <=29 and the
caller supplies its already obtained full certificate. This verifies finite
arithmetic receipts, not arbitrary unit-lattice generators.

Coverage through 151 is a bounded character result. The exact direction is
R_U=I*R, so hR<HR gives N*s*L<HR*I, NOT I<=151. No I=1 or exact
regulator/class number follows. The --public/--short-output base is checked
against its GP principal-ideal valuations, canonical block weights and rank-two
receipts; it is not an arbitrary lattice-generating assumption. This is an
external, reproducible GP computation, not a new Lean object. No exact-unit
upper index, ordinary regulator, hrows argument or new Lean theorem follows.
"""
from __future__ import annotations

from argparse import ArgumentParser
from contextlib import redirect_stdout
from datetime import datetime, timezone
from hashlib import sha256
from io import TextIOWrapper
import importlib.util
import json
import math
from pathlib import Path
import re
import sys
import time
from zipfile import ZipFile

from common import (ROOT, SHORT, ARCHIVE, OLD_PRIMES, PAIR_SHA,
                    EXPANDED_SHA, GP_SHA, require_interpreter, require_source,
                    source_digest, prerequisites, resolve_base, sha, input_bytes)

C1 = 64023127168000
K = 3436517841995946837496929249
A = -35676022072134269484503481261046298223875964999429256003
C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
F = (C1, 3*K, -3858878002265332645698861066081585182608,
     -69043295714402138353376748510210837676894689434302674)
M, N = 149155, 92638


def nums(line: str, name: str) -> list[int]:
    match = re.search(re.escape(name) + r"=\[([0-9, -]+)\]", line)
    assert match, line
    return list(map(int, match.group(1).replace(" ", "").split(",")))


def one_line(lines: list[str], prefix: str) -> str:
    found = [line for line in lines if line.startswith(prefix)]
    assert len(found) == 1, (prefix, len(found))
    return found[0]


def is_prime_exact(n: int) -> bool:
    return 2 <= n < 2**32 and all(n % d for d in range(2, math.isqrt(n) + 1))


def parse_bounds(base: Path) -> dict:
    """Use public exact HR and short LU, not a hidden or copied R/h-class estimate."""
    result = prerequisites(151)
    lo, hi = int(result["subgroup_log_determinant_L"]), int(result["subgroup_log_determinant_U"])
    raw = [line.split() for line in (base / "05-dyadic.txt").read_text(encoding="ascii").splitlines()
           if line.startswith("subgroup_regulator ")]
    assert len(raw) == 1 and len(raw[0]) == 4 and int(raw[0][3]) == 1600
    a, b = int(raw[0][1], 16), int(raw[0][2], 16)
    assert a < b < 0
    from fractions import Fraction
    denominator = 1 << int(raw[0][3])
    raw_lo, raw_hi = Fraction(-b, denominator), Fraction(-a, denominator)
    assert 0 < lo <= raw_lo < raw_hi <= hi, (lo, raw_lo, raw_hi, hi)
    result.update(raw_log_L=raw_lo, raw_log_U=raw_hi,
                  exact_log_determinant_L=lo, exact_log_determinant_U=hi)
    return result


def load_context(outcome: dict, run: Path, index: int):
    assert outcome.get("returncode") == 0
    assert outcome["status"] == "COMPLETE_CHARACTER_RUNNING_PENDING_INDEPENDENT_REPLAY"
    relative = outcome["receipt"]
    assert relative == f"receipts/p{outcome['p']:08d}-q{outcome['q']}-attempt{outcome['attempt']}.txt"
    assert re.fullmatch(r"receipts/p\d{8}-q\d+-attempt[1-9]\d*\.txt", relative)
    receipt = (run / relative).resolve(strict=True)
    assert receipt.is_file() and sha(receipt) == outcome["receipt_sha256"]
    assert (run / outcome["stderr"]).resolve(strict=True).read_bytes() == b""
    pair = receipt.with_suffix("") / "pair.txt"
    assert pair.is_file() and sha(pair) == PAIR_SHA
    # All data are paths ONLY within this controlled run, except the separate
    # base archive and real base directory supplied at verification time.
    p, q = outcome["p"], outcome["q"]
    raw = receipt.read_text(encoding="ascii")
    lines = raw.splitlines()
    assert re.fullmatch(rf"EXPECTED_END_MARKER RESIDUE_SATURATION_COMPLETE q={q} saturation_primes={p} seconds=[0-9.]+", lines[-1])
    assert one_line(lines, "REQUESTED_INDEX_PRIMES ") == f"REQUESTED_INDEX_PRIMES [{p}]"
    assert one_line(lines, "Q_PRIME_TRIAL_DIVISION_PROVEN") == f"Q_PRIME_TRIAL_DIVISION_PROVEN q={q} result=True"
    assert q < 2**32 and is_prime_exact(q) and q % 12 == 1 and q % p == 1
    roots = nums(one_line(lines, "SPLIT_ROOTS_CERTIFIED"), "roots")
    assert len(roots) == len(set(roots)) == 3
    assert all(0 <= r < q and (r*r*r+A*r+C) % q == 0 for r in roots)
    assert (-sum(roots)) % q == 0
    assert sum(roots[i]*roots[j] for i in range(3) for j in range(i+1, 3)) % q == A % q
    assert math.prod(roots) % q == -C % q
    isos = [-(r+K) * pow(C1, -1, q) % q for r in roots]
    assert isos == nums(one_line(lines, "RAW_ISO_CERTIFIED"), "isos")
    assert len(set(isos)) == 3 and C1 % q
    assert all(sum(coeff*z**(3-j) for j, coeff in enumerate(F)) % q == 0 for z in isos)
    assert one_line(lines, "RAW_FACTOR_RESIDUE_PRECHECK").endswith("zero_examples=[]")
    assert one_line(lines, "SUPPORT_COUNTS") == "SUPPORT_COUNTS [78455, 78455] union=78455 nonzero_terms=156910"
    assert one_line(lines, "SUPPORT_LF_SHA256") == "SUPPORT_LF_SHA256 " + PAIR_SHA
    assert one_line(lines, "WEIGHT_L1_BITS") == "WEIGHT_L1_BITS [32438902, 32444416] max_abs_weight_bits=[421, 421] negative_counts=[39284, 39224]"
    assert one_line(lines, "ADAPTED_SHORT_WEIGHTS") == "ADAPTED_SHORT_WEIGHTS support [78455, 78455] raw_iso_semantics_preserves_sign"
    assert "NOT_YET full_saturation full_regulator unit_index classNumber ordinary_generation" in lines
    return dict(p=p, q=q, ex=(q-1)//p, roots=roots, isos=isos,
                lines=lines, raw=raw, receipt=receipt, index=index,
                residues=[[1]*3, [1]*3])


def canonical_raw_weights(base: Path, expanded: Path, contexts: list[dict]):
    """Reconstruct raw weights from the sealed tape, with independent base output equality."""
    entries = input_bytes()  # binds contents to public ShortUnitCertificate archive before ZIP slicing.
    with ZipFile(ARCHIVE) as archive:
        assert set(archive.namelist()) == set(entries) and len(archive.namelist()) == 3
        for name, raw in entries.items():
            assert archive.read(name) == raw
        with TextIOWrapper(archive.open("v2minor.ids"), encoding="ascii") as stream:
            assert stream.readline().split() == ["K28ROWS1", str(M), str(N), str(N)]
            selected = list(map(int, stream))
        chosen = set(selected)
        assert selected == sorted(chosen) and len(chosen) == N
        additions, pivoted, columns = [], set(), set()
        with TextIOWrapper(archive.open("inact64.ops"), encoding="ascii") as stream:
            assert stream.readline().split() == ["K28INACTOPS1", str(M), str(N)]
            for line in stream:
                op, *args = line.split()
                if op == "+":
                    i, j, a = map(int, args)
                    assert i not in pivoted and j in chosen and j not in pivoted and i != j and a
                    additions.append((i, j, a)); continue
                if op == "p":
                    i, c = map(int, args); assert i in chosen and i not in pivoted; pivoted.add(i)
                else:
                    assert op == "s"; c, = map(int, args)
                assert c not in columns and 0 <= c < N; columns.add(c)
        assert len(columns) == N and len(chosen-pivoted) == 9954
        seeds = sorted((chosen-pivoted) | set(sorted(set(range(M))-chosen)[:96]))
        weights = [(0,0)] * M
        with require_source(SHORT / "compact-source-pair.hex").open(encoding="ascii") as stream:
            for i in seeds:
                row, x, y = stream.readline().split()
                assert int(row) == i and all(re.fullmatch(r"-?[0-9a-f]+", s) for s in (x,y))
                weights[i] = int(x, 16), int(y, 16)
            assert not stream.read().strip()
        for i, j, a in reversed(additions):
            x, y = weights[i]
            if x or y:
                u, v = weights[j]; weights[j] = u-a*x, v-a*y
        expanded_hash, gp_hash, pair_hash = sha256(), sha256(), sha256()
        counts, negative_counts, l1_bits = [0,0], [0,0], [0,0]
        support = 0
        with TextIOWrapper(archive.open("RelationInput.txt"), encoding="ascii") as stream:
            with (base / "input-data/RelationInput.txt").open(encoding="ascii", newline="") as literal:
                for i, line in enumerate(stream):
                    assert literal.readline().replace("\r\n", "\n") == line
                    assert line.startswith("[") and line.endswith("]\n")
                    a, b, numerator, denominator = map(int, line.strip()[1:-1].split(","))
                    x, y = weights[i]
                    assert a*C1-b*K or b
                    t = b*K-C1*a
                    assert denominator > 0 and numerator
                    assert (-t**3-A*t*b*b+C*b**3)*denominator == numerator*C1**3, i
                    if not (x or y):
                        continue
                    support += 1
                    expanded_hash.update(f"{i} {x:x} {y:x}\n".encode("ascii"))
                    gp_hash.update(f"[{i}, {a}, {b}, {numerator}, {denominator}, {x}, {y}]\n".encode("ascii"))
                    for k, weight in enumerate((-y,-x)):
                        if not weight:
                            continue
                        pair_hash.update(f"{k} {i} {weight}\n".encode("ascii"))
                        counts[k] += 1; l1_bits[k] += abs(weight).bit_length(); negative_counts[k] += weight < 0
                        for ctx in contexts:
                            q = ctx["q"]
                            for j, iso in enumerate(ctx["isos"]):
                                z = (a+b*iso) % q
                                assert z, (ctx["p"], i, j, "zero raw factor: no conclusion at this q")
                                ctx["residues"][k][j] = ctx["residues"][k][j] * pow(z, weight % (q-1), q) % q
                assert i == M-1 and not stream.read().strip()
                assert literal.read() == ""
        assert support == 78455 and counts == [78455,78455]
        assert l1_bits == [32438902,32444416] and negative_counts == [39284,39224]
        assert expanded_hash.hexdigest() == EXPANDED_SHA
        assert gp_hash.hexdigest() == GP_SHA and pair_hash.hexdigest() == PAIR_SHA
        assert sha(expanded) == EXPANDED_SHA
        literal_gp = (base / "raw-unit-input.txt").read_bytes()
        normalized_gp = literal_gp.replace(b"\r\n", b"\n")
        assert b"\r" not in normalized_gp and sha256(normalized_gp).hexdigest() == GP_SHA
        assert (base / "04-finite-places.txt").read_text(encoding="ascii").splitlines() == [
            "SHORT_UNIT_ALL_FINITE_PLACES_VANISH support=78455 nonzero valuations=1433477 union=78361"]
        print("INDEPENDENT_LITERAL_RAW_WEIGHTS_OK support=78455 norm_rows=149155", flush=True)
        print("CANONICAL_INPUT_CONTENT_MATCHED pair, expanded and external GP stream", flush=True)


def verify_new(ctx: dict, base: Path):
    q, p, exponent = ctx["q"], ctx["p"], ctx["ex"]
    assert is_prime_exact(p) and 2 < p <= 151 and exponent == (q-1)//p
    reps = [(1,b) for b in range(p)] + [(0,1)]
    # These p+1 exact representatives cover nonzero pairs in (Z/p)^2 modulo
    # multiplication by nonzero scalars. This is NOT a free claim about the
    # global unit lattice: base replay supplies the specific two-unit plane.
    classes = {min((s*a%p, s*b%p) for s in range(1,p)) for a in range(p) for b in range(p) if a or b}
    assert classes == set(reps) and len(reps) == p+1
    u = {3:ctx["residues"][0], 4:ctx["residues"][1]}
    for k in (3,4):
        assert u[k] == nums(one_line(ctx["lines"], f"UNIT_RESIDUES q={q} candidate={k} "), "values")
        assert all(0 < z < q for z in u[k]) and math.prod(u[k]) % q in (1,q-1)
    begins = re.findall(r"^P_BEGIN p=(\d+) quotient_exponent=(\d+)$", ctx["raw"], re.MULTILINE)
    assert [(int(p0),int(ex0)) for p0,ex0 in begins] == [(p,exponent)]
    for a,b in reps:
        residues = [pow(u[3][j],a,q)*pow(u[4][j],b,q)%q for j in range(3)]
        characters = [pow(z,exponent,q) for z in residues]
        assert all(pow(chi,p,q) == 1 for chi in characters)
        assert any(chi != 1 for chi in characters), (q,p,a,b)
        assert nums(one_line(ctx["lines"],f"P_CHARACTER p={p} rep={a},{b} "), "residues") == residues
        assert nums(one_line(ctx["lines"],f"P_CHARACTER p={p} rep={a},{b} "), "characters") == characters
        cert = one_line(ctx["lines"],f"P_NONPOWER_CERT p={p} rep={a},{b} ")
        assert "accepted=True" in cert and "reason=FINITE_FIELD_CHARACTER" in cert
    assert one_line(ctx["lines"],f"P_SATURATION_OF_TWO_GENERATOR_SUBGROUP_MOD_TORSION p={p} ").endswith(f"certified=True projective_cases={p+1}/{p+1}")
    print(f"INDEPENDENT_NEW_CHARACTERS_OK p={p} q={q} projective={p+1}/{p+1}", flush=True)
    return dict(p=p,q=q,projective=p+1,all_nonpowers=True)


def load_public_checker():
    source = require_source(SHORT / "independent_residues.py")
    spec = importlib.util.spec_from_file_location("short_unit_base_character_replay", source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def replay_base(base_argument: Path, expanded: Path | None = None):
    from SelectAndRun import check_base
    base, expanded = resolve_base(base_argument, expanded)
    base_receipts = check_base(base, expanded)
    module = load_public_checker()
    assert module.check(base, base_receipts, source=SHORT) == 6469693230
    print("OLD_INDEX_PRIMES_2_TO_29_REPLAY_OK all projective classes, not full saturation", flush=True)
    return base, expanded, base_receipts


def negative_control(ctx: dict, base: Path, expanded: Path, output: Path):
    # A copy receives a valid p-th root but not the recomputed character.
    victim = ctx["receipt"]
    raw = victim.read_text(encoding="ascii")
    p, q = ctx["p"], ctx["q"]
    prefix = f"P_CHARACTER p={p} rep=1,0 "
    oldline = one_line(raw.splitlines(), prefix)
    values = nums(oldline, "characters")
    tampered = (values[0] + 1) % q
    while tampered == 0 or tampered == values[0] or pow(tampered, p, q) != 1:
        tampered = (tampered + 1) % q
    newline = re.sub(r"characters=\[[^]]+\]", f"characters=[{tampered},{values[1]},{values[2]}]", oldline, count=1)
    assert newline != oldline
    control = output / "invalid-control"
    control.mkdir(parents=True)
    (control / "empty.txt").write_bytes(b"")
    receipts = control / "receipts"
    receipts.mkdir()
    actual = receipts / victim.name
    actual.write_bytes(raw.replace(oldline,newline,1).encode("ascii"))
    outcome = {"p":p,"q":q,"attempt":ctx["index"]+1,"returncode":0,
               "status":"COMPLETE_CHARACTER_RUNNING_PENDING_INDEPENDENT_REPLAY",
               "receipt":f"receipts/{victim.name}", "stderr":"empty.txt",
               "receipt_sha256":sha(actual)}
    control_pair = control / actual.relative_to(control).with_suffix("")
    control_pair.mkdir()
    source_pair = victim.with_suffix("") / "pair.txt"
    assert source_pair.is_file()
    (control_pair / "pair.txt").write_bytes(source_pair.read_bytes())
    try:
        corrupt = load_context(outcome, control, ctx["index"])
        canonical_raw_weights(base, expanded, [corrupt])
        verify_new(corrupt, base)
    except AssertionError as error:
        import traceback
        where = traceback.extract_tb(error.__traceback__)[-1]
        assert where.name == "verify_new" and "characters" in (where.line or ""), where
        print(f"NEGATIVE_CONTROL_TAMPERED_CHARACTER_REJECTED at verify_new:{where.lineno}", flush=True)
    else:
        raise AssertionError("invalid control was not rejected")




def run_verifier(run_dir: Path, base_argument: Path, expanded_path: Path | None, output: Path):
    run = run_dir.resolve(strict=True)
    plan = json.loads((run / "plan.json").read_text(encoding="utf-8"))
    assert plan["kind"] == "K28_SHORT_UNIT_PROJECTIVE_CHARACTER_SEARCH_v1_NOT_A_BOUNDED_PROOF"
    assert "END_UTC" in plan and plan["source_unchanged"] is True and source_digest() == plan["source_sha256"]
    assert plan["prerequisites"] == prerequisites(151), plan["prerequisites"]
    results = plan["results"]
    # A supplied complete base is not interpreted as replacing the current or
    # independently still-open exact valuation/global unit objects.
    source = plan["base_source"]
    assert base_argument is not None or source.startswith("research/")
    if base_argument is None:
        base_argument = ROOT / source
        if expanded_path is None:
            expanded_path = base_argument / "expanded.hex"
    base, expanded, base_receipts = replay_base(base_argument, expanded_path)
    for name, expected in plan["base"].items():
        assert sha(base / name) == expected, name
    bounds = parse_bounds(base)
    successes = [r for r in results if r["status"] == "COMPLETE_CHARACTER_RUNNING_PENDING_INDEPENDENT_REPLAY"]
    if successes != results or len({r["p"] for r in successes}) != len(successes) or len(results) != 26:
        print("REJECTED: only complete character searches present repeated no complete bounded character exclusion", flush=True)
        return None
    contexts = []
    for index, result in enumerate(successes):
        contexts.append(load_context(result, run, index))
    primes = sorted(ctx["p"] for ctx in contexts)
    covered = sorted(OLD_PRIMES + primes)
    all_primes = [p for p in range(2,152) if is_prime_exact(p)]
    assert all_primes[-1] == 151 and len(all_primes) == 36 and len(primes) == 26
    complete_bound = covered == all_primes
    assert complete_bound
    canonical_raw_weights(base, expanded, contexts)
    new_receipts = [verify_new(ctx, base) for ctx in contexts]
    control = output / "negative-control"
    negative_control(contexts[0], base, expanded, control)
    conclusion = {
        "kind": "SHORT_UNIT_BOUNDED_CHARACTER_ARITHMETIC_ONLY",
        "START_UTC": datetime.now(timezone.utc).isoformat(),
        "source_sha256": plan["source_sha256"],
        "base_receipts": [f"{name}: {sha(path)}" for name,path in zip(plan["base_receipt_names"], base_receipts, strict=True)],
        "index_prime_exclusions_complete_through": 151, "complete_coverage_through_bound": complete_bound,
        "character_replays": new_receipts,
        "warning": "no upper index bound or I=1 follows from R_U=I*R and hR<HR. Full saturation, exact regulator and class number remain open.",
        "correct_inequality": "N*s*L<HR*I, not N*s*I*L<HR; the ratio N*s/I is bounded, not each factor individually.",
        "external_implication_condition": "In the checked global unit lattice, this establishes absence of every index prime <=151. To infer I=1 would require a separately proved global index ceiling <=151 or complete saturation.",
        "not_exact_index_bound": 151,
        "does_not_construct": ["new global unit object", "fundamental-unit Lean theorem", "class number", "true ordinary regulator"],
    }
    print("BOUNDED_CHARACTER_COVERAGE_COMPLETE old=10 new=26 all=36 bound=151", flush=True)
    print("NO_I_UPPER_BOUND_OR_I_EQUALS_ONE; every index prime <=151 is excluded", flush=True)
    print("NOT_A_NEW_FUNDAMENTAL_UNIT_OR_CLASS_NUMBER_CLAIM", flush=True)
    (output / "verification.json").write_text(json.dumps(conclusion, indent=2)+"\n", encoding="utf-8", newline="\n")
    print("VERIFIED_ARITHMETIC_RECEIPTS_NO_CLASS_NUMBER", flush=True)
    return conclusion


def main() -> int:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, required=True, help="private output from SelectAndRun.py")
    parser.add_argument("--short-output", type=Path, help="already freshly obtained and separately reviewed full base directory")
    parser.add_argument("--public", type=Path, help="explicit prior full base directory; supplying it alone does not imply I=1")
    parser.add_argument("--expanded", type=Path, help="canonical expanded short pair from the same full base")
    parser.add_argument("--output", type=Path, required=True, help="NEW PRIVATE report directory (reports stay outside Git)")
    args = parser.parse_args()
    require_interpreter()
    if args.run is None:
        parser.error("--run PATH is required (directories are arguments, no boolean --run switch)")
    if args.short_output is not None and getattr(args, "public", None) is not None:
        parser.error("choose exactly one of --short-output and --public")
    if args.short_output is None and getattr(args, "public", None) is None:
        parser.error("default replay of a freestanding complete base uses --public; initial base must be supplied via --short-output")
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    transcript = output / "verification.txt"
    started = time.monotonic()
    with transcript.open("x", encoding="utf-8", newline="\n") as stream:
        class Tee:
            def write(self, text):
                sys.__stdout__.write(text); stream.write(text); return len(text)
            def flush(self):
                sys.__stdout__.flush(); stream.flush()
        with redirect_stdout(Tee()):
            try:
                result = run_verifier(args.run, args.short_output or getattr(args, "public", None), args.expanded, output)
                print(f"VERIFIER_ELAPSED_SECONDS {time.monotonic()-started:.3f}", flush=True)
                return 0 if result is not None else 2
            except Exception:
                print("VERIFICATION_FAILED: no complete bounded-character receipt; no unit-index or class-number conclusion", flush=True)
                raise


if __name__ == "__main__":
    raise SystemExit(main())
