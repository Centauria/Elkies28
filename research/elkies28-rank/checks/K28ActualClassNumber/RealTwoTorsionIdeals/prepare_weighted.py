"""Replay the literal W/CSR interface and emit a sparse exact GP input package.

No normalized relations or inferred unit weights are used. The native phase
still has to prove per-row complete norms/HNF factorizations and root labels;
this program only exports source literals and checks their integral identity.
"""
from __future__ import annotations
import argparse
import ast
import csv
import hashlib
import json
from pathlib import Path
import sys
import time
from datetime import datetime, timezone

if sys.version_info[:2] != (3, 12):
    raise RuntimeError("Standard CPython 3.12 is required")
if sys.flags.optimize:
    raise RuntimeError("PYTHONOPTIMIZE must not disable source/certificate assertions")

# These fingerprints identify the independently verified literal K28 artifacts,
# not handcrafted weights or transformed relations. Use matching Lean-produced
# literal weights and the matching literal raw CSR.
VERIFIED_LITERAL_WEIGHTS_SHA256 = 'cb51529396f45ec712f9afc59ed7433054179fe4894f2eb711f44fd73489fdda'
VERIFIED_RAW_CSR_SHA256 = 'c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1'

# Inputs and destinations are explicit CLI arguments, not coworker scratch paths.
DROPS = [0,5,11,14,15,16,17,18,20,21,22,24,25,26,27,28,29,30,32,33]
SPECIAL = (
    (0,2,"theta",1), (1,2,"theta",0),
    (2,3,"beta",2), (3,3,"beta",1), (4,3,"beta",0),
    (5,5,"eta5",4), (6,5,"eta5",2), (7,5,"eta5",3),
    (8,7,"etaX",4), (9,11,"etaX",3), (10,13,"etaX",9),
    (11,17,"delta",4), (12,17,"delta",9),
    (13,19,"delta",4), (14,19,"delta",18),
    (4899,48463,"beta",5956), (4900,48463,"beta",36551))


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
        return h.hexdigest()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", required=True, type=Path)
    parser.add_argument("--raw-input", "--relation-input", dest="relation_input", required=True, type=Path,
                        help='literal raw [a,b,NN,dn] input; --relation-input is the backward-compatible alias')
    parser.add_argument("--raw-csr", required=True, type=Path)
    parser.add_argument("--root-labels", required=True, type=Path)
    parser.add_argument("--output-dir", required=True, type=Path)
    args = parser.parse_args(argv)
    weights_path = args.weights.resolve()
    relation_path = args.relation_input.resolve()
    csr_path = args.raw_csr.resolve()
    labels_path = args.root_labels.resolve()
    dest = args.output_dir.resolve()
    if dest.exists():
        raise RuntimeError("fresh destination required: " + str(dest))
    started = datetime.now(timezone.utc)
    tic = time.monotonic()
    if digest(weights_path) != VERIFIED_LITERAL_WEIGHTS_SHA256:
        raise ValueError("literal W hash mismatch")
    if digest(csr_path) != VERIFIED_RAW_CSR_SHA256:
        raise ValueError("CSR hash mismatch")
    weights: list[list[int] | None] = [None] * 149155
    nz = [0] * 20
    odd = [0] * 20
    with weights_path.open(encoding="utf-8", newline="") as f:
        reader = csv.reader(f, delimiter=" ")
        state = "header"
        count = 0
        for parts in reader:
            if not parts or not parts[0]:
                continue
            if state == "header":
                if parts[:4] != ["K28_LITERAL_WEIGHTS_V1", "20", "149155"]:
                    raise ValueError(parts)
                state = "drop"
                continue
            if parts[0].startswith("#"):
                if parts[0] == "#rawDrops":
                    actual = ast.literal_eval(" ".join(parts[1:]))
                    if actual != DROPS:
                        raise ValueError(actual)
                continue
            if len(parts) != 21:
                raise ValueError((count, len(parts)))
            idx, *wt = map(int, parts)
            if idx != count or len(wt) != 20 or any(v < 0 or v > 3 for v in wt):
                raise ValueError((idx, wt))
            weights[idx] = wt
            for t, v in enumerate(wt):
                nz[t] += v != 0
                odd[t] += v % 2
            count += 1
    if count != 149155 or any(v is None for v in weights):
        raise ValueError(count)
    residual = [dict() for _ in range(20)]
    raw_rows: list[list[list[int]]] = [[] for _ in range(149155)]
    seen_columns: set[int] = set()
    entries = 0
    csr_rows = 0
    with csr_path.open(encoding="ascii", newline="") as f:
        if f.readline().strip() != "# rows 149155 columns 92945":
            raise ValueError("CSR shape")
        for i, line in enumerate(f):
            if i >= 149155:
                raise ValueError(("extra CSR record before EOF", i + 1, line[:100]))
            row: list[list[int]] = []
            for token in line.split():
                pair = token.split(":")
                if len(pair) != 2:
                    raise ValueError(("malformed CSR token", i, token))
                j, v = map(int, pair)
                if not (0 <= j < 92945) or v == 0 or (row and j <= row[-1][0]):
                    raise ValueError((i, token))
                row.append([j, v])
                seen_columns.add(j)
                entries += 1
                wt = weights[i]
                assert wt is not None
                for t in range(20):
                    u = wt[t] * v % 4
                    if u:
                        residual[t][j] = (residual[t].get(j, 0) + u) % 4
            # An empty record is a zero row, not an implicit end-of-file marker.
            raw_rows[i] = row
            csr_rows += 1
    if csr_rows != 149155:
        raise ValueError(("CSR must have exactly 149155 records before EOF", csr_rows))
    if entries != 2848019 or len(seen_columns) != 92638:
        raise ValueError((entries,len(seen_columns)))
    full_zero = set(range(92945)) - seen_columns
    if len(full_zero) != 307:
        raise ValueError(len(full_zero))
    for t, drop in enumerate(DROPS):
        for j in range(92945):
            u = residual[t].get(j, 0)
            if u != (2 if j == drop else 0):
                raise ValueError((t,j,u,drop))
    relation_text = relation_path.read_text(encoding="ascii").splitlines()
    if len(relation_text) != 149155:
        raise ValueError(("literal RelationInput record count", len(relation_text)))
    relation_rows: list[list[int]] = []
    for i, text in enumerate(relation_text):
        vals = ast.literal_eval(text)
        if not isinstance(vals, list) or len(vals) != 4 or not all(type(v) is int for v in vals):
            raise ValueError(("nonliteral relation", i))
        if (vals[0] == 0 and vals[1] == 0) or vals[2] == 0 or vals[3] == 0:
            raise ValueError(("zero raw element or zero norm numerator/denominator", i))
        relation_rows.append(vals)
    labels: list[tuple[int, int, int, int, str, str]] = []
    with labels_path.open(encoding="utf-8", newline="") as f:
        for d in csv.DictReader(f, delimiter="\t"):
            labels.append((int(d["rawColumn"]),int(d["rationalPrime"]),int(d["rawRoot"]),int(d["translatedRoot"]),d["Datum"],d["sourceRef"]))
    if len(labels) != 92945 or [x[0] for x in labels] != list(range(92945)):
        raise ValueError("label count")
    by_special = {x[0]: x[1:] for x in SPECIAL}
    if sorted(set(raw for raw, p, raw_root, root, datum, ref in labels if datum == "special")) != sorted(by_special):
        raise ValueError("special indexes")
    dest.mkdir(parents=True)
    used = [i for i in range(149155) if any(weights[i])]  # type: ignore[arg-type]
    with (dest / "rows.gp").open("w", encoding="ascii") as f, (dest / "rowcsrs.gp").open("w", encoding="ascii") as g:
        for i in used:
            wt = weights[i]
            assert wt is not None
            vals = relation_rows[i]
            f.write(f"[{i}, " + ", ".join(map(str,vals)) + ", " + ", ".join(map(str,wt)) + "]\n")
            g.write(f"[{i}, " + str(raw_rows[i]).replace(" ", "") + "]\n")
    with (dest / "roots.gp").open("w", encoding="ascii") as f:
        for raw, p, raw_root, root, datum, ref in labels:
            if datum != "special":
                f.write(f"[{raw},{p},{raw_root},{root}]\n")
    with (dest / "specials.gp").open("w", encoding="ascii") as f:
        for row in SPECIAL:
            f.write(str(list(row)).replace("'",'"').replace(" ","") + "\n")
    report = {
        "started_utc": started.isoformat(), "finished_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_seconds": time.monotonic()-tic, "rows": 149155, "columns":92945,
        "retained_columns":92638,"globally_zero_raw_columns":sorted(full_zero),
        "raw_nonzero_entries":entries,"weights_nonzero_counts":nz,"weights_odd_counts":odd,
        "full_W_mod4_product": "sum_i W[t,i]*rawEntry[i,c] = 2 iff c=rawDrops[t], else 0 (mod 4)",
        "all_weights_independent_replay": True, "used_rows":len(used),
        "native_valuations_proved": False, "actual_class_number_claimed":False,
        "raw_csr_records_read_to_EOF": csr_rows,
        "b_zero_used_rows": [i for i in used if relation_rows[i][1] == 0],
        "input_sha256": {"weights":digest(weights_path),"relation_input":digest(relation_path),
                         "csr":digest(csr_path),"root_labels":digest(labels_path)},
        "special_source_locations": {"first":"proof/K28Special.lean:73-187","p48463":"proof/K28Special.lean:211-243",
                                    "p5":"proof/K28PrimeFive.lean:26-27,283-319",
                                    "delta":"proof/IntermediateDelta.lean:11-22","intermediateFactors":"proof/IntermediateFibres.lean:12-17,45-50"},
        "python":sys.version,
    }
    (dest / "preparation.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k:v for k,v in report.items() if k not in ("globally_zero_raw_columns","b_zero_used_rows","input_sha256")}, indent=2))
    print("b0 used count", len(report["b_zero_used_rows"]), "first", report["b_zero_used_rows"][:10])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
