#!/usr/bin/env python3
"""Independent private structural audit for generate_non_scalar_batch.py.

This checker intentionally does not import the batch generator.  It reruns the
existing independent Row audit, re-reads every selected source, and checks the
batch layout spans and canonical manifest byte-for-byte.  It never invokes Lean.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
SCHEMA = "elkies28-non-scalar-batch-manifest-v1"
MODE = "exact-standalone-row-body-concatenation-v1"
PROOF_BOUNDARY = "Source packaging only; no Lean compilation or proof verification performed."
SHA = re.compile(r"^[0-9a-f]{64}$")
IMPORT = re.compile(rb"import ([A-Za-z0-9_.]+)\n")
DECL = re.compile(rb"^(?:def|theorem) ([A-Za-z0-9_']+)", re.M)
REC_ANY = re.compile(rb"^[ \t]*set_option[ \t]+maxRecDepth\b.*$", re.M)
REC_LITERAL = re.compile(rb"^set_option maxRecDepth ([0-9]+)$", re.M)
HEARTBEAT = re.compile(rb"^[ \t]*set_option[ \t]+maxHeartbeats\b", re.M)
AXIOM_DECL = re.compile(rb"^[ \t]*(?:axiom|axioms|constant|constants)\b", re.M)
FORBIDDEN = re.compile(rb"\b(?:sorry|admit|postulate|native_decide|unsafe|opaque|implemented_by)\b")
FORBIDDEN_COMPLETION_KEYS = {
    "complete", "completed", "proofcomplete", "proofcompleted",
    "verified", "leanverified", "success",
}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def canonical(value: object) -> bytes:
    return (json.dumps(value, sort_keys=True, ensure_ascii=False, allow_nan=False,
                       separators=(",", ":")) + "\n").encode()


def rooted(path: Path) -> Path:
    result = path.resolve()
    require(result == ROOT or ROOT in result.parents, f"outside checkout: {path}")
    return result


def rel(path: Path) -> str:
    return path.resolve().relative_to(ROOT).as_posix()


def check_completion_keys(value: object) -> None:
    if isinstance(value, dict):
        for key, child in value.items():
            require(isinstance(key, str) and key.lower() not in FORBIDDEN_COMPLETION_KEYS,
                    f"forgeable completion/status key is forbidden: {key}")
            check_completion_keys(child)
    elif isinstance(value, list):
        for child in value:
            check_completion_keys(child)


def row_audit(plan: Path, rows: Path, generator: Path, checker: Path,
              expected_plan: str, expected_generator: str, plan_data: dict) -> None:
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    result = subprocess.run(
        [sys.executable, str(checker), "--plan", str(plan), "--shard", str(rows),
         "--generator", str(generator)],
        cwd=ROOT, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, timeout=300, check=False,
    )
    require(result.returncode == 0,
            "existing Row audit failed: " +
            (result.stderr + result.stdout).decode(errors="replace")[-3000:])
    audit = json.loads(result.stdout)
    for key, value in {
        "start": plan_data["start"], "stop": plan_data["stop"],
        "rows": plan_data["stop"] - plan_data["start"],
        "planSha256": expected_plan, "generatorSha256": expected_generator,
    }.items():
        require(audit.get(key) == value, f"existing Row audit result mismatch: {key}")


def audit(args: argparse.Namespace) -> dict:
    plan_path, rows_path, out = map(rooted, (args.plan, args.rows, args.out))
    generator, checker = map(rooted, (args.row_generator, args.row_checker))
    batch_generator = rooted(ROOT / "scripts/non-scalar/generate_non_scalar_batch.py")
    planner = rooted(ROOT / "scripts/non-scalar/shard_plan.py")
    replay = rooted(ROOT / "scripts/non-scalar/replay_data.py")
    start, stop = args.start, args.stop
    require(0 <= start < stop <= 133640, "invalid requested interval")
    require(out.is_dir(), f"missing batch output directory: {out}")
    plan_bytes = plan_path.read_bytes()
    plan_sha = digest(plan_bytes)
    generator_sha, checker_sha = file_digest(generator), file_digest(checker)
    require(plan_sha == args.plan_sha256 and SHA.fullmatch(plan_sha) is not None,
            "source-plan SHA/pin mismatch")
    require(generator_sha == args.row_generator_sha256 and SHA.fullmatch(generator_sha) is not None,
            "Row generator SHA/pin mismatch")
    require(checker_sha == args.row_checker_sha256 and SHA.fullmatch(checker_sha) is not None,
            "Row checker SHA/pin mismatch")
    plan = json.loads(plan_bytes)
    require(plan["schema"] == "elkies28-non-scalar-source-plan-v1", "wrong plan schema")
    full_start, full_stop = plan["start"], plan["stop"]
    full_numbers = list(range(full_start, full_stop))
    require(full_start <= start < stop <= full_stop <= 133640, "batch outside source plan")
    require(plan["rowNumbers"] == full_numbers and
            [row["row"] for row in plan["rows"]] == full_numbers and
            plan["summary"]["rowCount"] == len(full_numbers), "plan coverage mismatch")
    require(plan["generatorSha256"] == file_digest(planner), "planner binding mismatch")
    require(plan["replayDataSha256"] == file_digest(replay), "replay binding mismatch")
    row_audit(plan_path, rows_path, generator, checker, plan_sha, generator_sha, plan)

    shard = f"R{full_start:06d}R{full_stop:06d}"
    module = f"NonScalar.GeneratedShards.{shard}.Batch{start:06d}{stop:06d}"
    filename = f"Batch{start:06d}{stop:06d}.lean"
    require({entry.name for entry in out.iterdir()} == {filename, "BatchManifest.json"},
            "output directory must contain exactly one Batch source and BatchManifest.json")
    batch = (out / filename).read_bytes()
    manifest_bytes = (out / "BatchManifest.json").read_bytes()
    manifest = json.loads(manifest_bytes)
    require(manifest_bytes == canonical(manifest), "manifest is not canonical JSON bytes")
    check_completion_keys(manifest)
    require(manifest["schema"] == SCHEMA and manifest["schemaVersion"] == 1 and
            manifest["mode"] == MODE and manifest["proofBoundary"] == PROOF_BOUNDARY,
            "manifest schema/mode/proof boundary mismatch")
    require(manifest["coverage"] == {
        "start": start, "stop": stop, "rowCount": stop - start,
        "rowNumbers": list(range(start, stop)),
    }, "manifest coverage/order mismatch")
    require(manifest["sourcePlanInterval"] == {
        "start": full_start, "stop": full_stop, "rowCount": full_stop - full_start, "shard": shard,
    }, "manifest full-plan interval mismatch")
    bindings = manifest["bindings"]
    require(bindings["sourcePlan"] == {
        "path": rel(plan_path), "sha256": plan_sha, "schema": plan["schema"],
        "plannerPath": rel(planner), "plannerSha256": plan["generatorSha256"],
        "replayDataPath": rel(replay), "replayDataSha256": plan["replayDataSha256"],
        "rawSourceSha256": plan["sources"],
    }, "manifest source-plan binding mismatch")
    require(bindings["rowGenerator"] == {"path": rel(generator), "sha256": generator_sha},
            "manifest Row generator binding mismatch")
    require(bindings["rowChecker"] == {"path": rel(checker), "sha256": checker_sha},
            "manifest Row checker binding mismatch")
    require(bindings["batchGenerator"] == {
        "path": rel(batch_generator), "sha256": file_digest(batch_generator),
    }, "manifest batch generator binding mismatch")
    require(manifest["batch"] == {
        "module": module, "path": filename, "bytes": len(batch), "sha256": digest(batch),
    }, "manifest batch identity/hash mismatch")
    require(manifest["rows"] and len(manifest["rows"]) == stop - start,
            "wrong manifest row count")

    sources = []
    all_imports = set()
    for expected_row, record in zip(range(start, stop), manifest["rows"]):
        require(record["row"] == expected_row, "manifest row order mismatch")
        path = rows_path / f"Row{expected_row:05d}.lean"
        source = path.read_bytes()
        require(record["source"] == {"path": rel(path), "bytes": len(source), "sha256": digest(source)},
                f"row {expected_row}: source identity/hash mismatch")
        header = (
            "-- Generated by scripts/non-scalar/generate_shard_rows.py; do not edit.\n"
            f"-- source-plan-sha256 {plan_sha}\n"
            f"-- generator-sha256 {generator_sha}\n"
        ).encode()
        require(source.startswith(header), f"row {expected_row}: source header binding mismatch")
        cursor = len(header)
        imports = []
        while True:
            match = IMPORT.match(source, cursor)
            if match is None:
                break
            name = match.group(1).decode("ascii")
            require(name != "NonScalar.All" and not name.startswith("NonScalar.GeneratedShards."),
                    f"row {expected_row}: forbidden import {name}")
            require(name not in imports, f"row {expected_row}: duplicate import {name}")
            imports.append(name)
            all_imports.add(name)
            cursor = match.end()
        require(imports and source[cursor:cursor + 1] == b"\n",
                f"row {expected_row}: malformed import/body boundary")
        body_offset = cursor + 1
        body = source[body_offset:]
        namespace = f"Elkies28.NonScalar.GeneratedShards.{shard}.Row{expected_row:05d}"
        theorem = f"row{expected_row:05d}_ordinaryPi"
        declaration = f"theorem {theorem} :".encode()
        request = f"#print axioms {theorem}".encode()
        require(source.startswith(f"namespace {namespace}\n".encode(), body_offset),
                f"row {expected_row}: namespace mismatch")
        require(body.endswith(b"\n" + request + b"\n\nend\n") and
                body.count(declaration) == 1 and body.count(request) == 1,
                f"row {expected_row}: unsupported theorem/axiom-request/tail layout")
        require(len(re.findall(rb"^#print[ \t]+axioms\b", body, re.M)) == 1,
                f"row {expected_row}: extra axiom request")
        require(HEARTBEAT.search(source) is None and AXIOM_DECL.search(source) is None and
                FORBIDDEN.search(source) is None, f"row {expected_row}: forbidden construct")
        rec_any, rec_literal = REC_ANY.findall(body), REC_LITERAL.findall(body)
        require(len(rec_any) == len(rec_literal) == 1 and int(rec_literal[0]) > 0,
                f"row {expected_row}: nonliteral/duplicate maxRecDepth")
        declarations = DECL.findall(body)
        require(declarations and len(declarations) == len(set(declarations)) and
                all(name.decode().startswith(f"row{expected_row:05d}_") for name in declarations),
                f"row {expected_row}: duplicate/foreign declaration")
        body_sha = digest(body)
        require(record["sourceBody"] == {
            "offset": body_offset, "bytes": len(body), "sha256": body_sha,
        }, f"row {expected_row}: standalone body span/hash mismatch")
        require(record["namespace"] == namespace and
                record["resourceSettings"] == {"maxRecDepth": int(rec_literal[0])},
                f"row {expected_row}: namespace/resource manifest mismatch")
        require(record["ordinaryPi"] == {
            "name": theorem, "fqName": f"{namespace}.{theorem}",
            "sourceOffset": body_offset + body.index(declaration),
            "batchOffset": record["batchBody"]["offset"] + body.index(declaration),
            "axiomRequest": request.decode(),
        }, f"row {expected_row}: FQ theorem/source/batch offset mismatch")
        sources.append((expected_row, source, header, body, namespace, record))
    require(manifest["imports"] == sorted(all_imports), "manifest sorted import union mismatch")

    prefix = (
        "-- Generated by scripts/non-scalar/generate_non_scalar_batch.py; do not edit.\n"
        f"-- batch-manifest-schema {SCHEMA}\n"
        f"-- mode {MODE}\n"
        f"-- source-plan-sha256 {plan_sha}\n"
        f"-- row-generator-sha256 {generator_sha}\n"
        f"-- row-checker-sha256 {checker_sha}\n"
        f"-- batch-generator-sha256 {file_digest(batch_generator)}\n"
        f"-- batch-module {module}\n"
        f"-- rows [{start},{stop})\n"
        "-- Source packaging only; no Lean compilation or proof verification performed.\n"
    ).encode() + b"".join(f"import {name}\n".encode() for name in sorted(all_imports)) + b"\n"
    require(batch.startswith(prefix), "batch header/import bytes differ from independently rebuilt prefix")
    cursor = len(prefix)
    for row, source, header, body, namespace, record in sources:
        require(record["batchRowBlock"] == {"offset": cursor}, f"row {row}: row-block offset mismatch")
        marker = f"-- batch-row {row}\n".encode()
        require(batch[cursor:cursor + len(marker)] == marker, f"row {row}: row marker mismatch")
        cursor += len(marker)
        require(batch[cursor:cursor + len(header)] == header, f"row {row}: original header mismatch")
        cursor += len(header)
        span = record["batchBody"]
        require(span == {"offset": cursor, "bytes": len(body), "sha256": digest(body)},
                f"row {row}: batch body span/hash mismatch")
        require(batch[cursor:cursor + len(body)] == body and batch.count(body) == 1,
                f"row {row}: batch body is not the exact unique standalone body")
        cursor += len(body)
        terminator = f"end {namespace}\n".encode()
        require(record["namespaceTerminator"] == {
            "offset": cursor, "bytes": len(terminator), "sha256": digest(terminator),
            "text": terminator.decode(),
        }, f"row {row}: explicit namespace terminator manifest mismatch")
        require(batch[cursor:cursor + len(terminator)] == terminator,
                f"row {row}: missing explicit old-namespace terminator")
        cursor += len(terminator)
        require(batch[cursor:cursor + 1] == b"\n", f"row {row}: row separator mismatch")
        cursor += 1
    require(cursor == len(batch), "unexpected/truncated bytes after final row")
    require(HEARTBEAT.search(batch) is None and AXIOM_DECL.search(batch) is None and
            FORBIDDEN.search(batch) is None, "forbidden construct in batch")
    require(len(REC_ANY.findall(batch)) == stop - start, "batch maxRecDepth count mismatch")
    return {
        "schema": SCHEMA, "coverage": manifest["coverage"],
        "batchSha256": digest(batch), "manifestSha256": digest(manifest_bytes),
        "rowCount": stop - start, "imports": len(all_imports),
        "proofBoundary": PROOF_BOUNDARY,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, required=True)
    parser.add_argument("--stop", type=int, required=True)
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--rows", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--row-generator", type=Path,
                        default=ROOT / "scripts/non-scalar/generate_shard_rows.py")
    parser.add_argument("--row-checker", type=Path,
                        default=ROOT / "scripts/non-scalar/check_shard_rows.py")
    parser.add_argument("--plan-sha256", required=True)
    parser.add_argument("--row-generator-sha256", required=True)
    parser.add_argument("--row-checker-sha256", required=True)
    args = parser.parse_args()
    print(json.dumps(audit(args), indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError, ValueError, KeyError, TypeError,
            json.JSONDecodeError, subprocess.TimeoutExpired) as error:
        raise SystemExit(f"INDEPENDENT BATCH AUDIT FAILED: {error}")
