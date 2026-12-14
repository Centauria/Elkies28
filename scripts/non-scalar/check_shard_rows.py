#!/usr/bin/env python3
"""Independently audit generated row-shard wiring against a source plan.

This checker deliberately does not import the row or column generators. It
checks actual a,b, raw/scaled lists, local theorem coverage, block references,
per-row ordinaryPi endpoints and interval coverage. Lean remains responsible
for checking the proofs themselves; this script catches generation omissions.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|postulate|native_decide|unsafe|opaque|implemented_by)\b"
    r"|set_option\s+maxHeartbeats"
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def integer(value: str) -> int:
    return int(value.strip().removeprefix("(").removesuffix(")"))


def definition_integer(text: str, name: str) -> int:
    match = re.search(rf"^def {re.escape(name)} : ℤ := (\(?-?\d+\)?)$", text, re.M)
    require(match is not None, f"missing integer definition {name}")
    return integer(match.group(1))


def definition_entries(text: str, name: str) -> list[tuple[int, int]]:
    match = re.search(rf"^def {re.escape(name)} .*? := (\[.*?\])$", text, re.M | re.S)
    require(match is not None, f"missing list definition {name}")
    body = match.group(1)
    entries = re.findall(
        r"\(\s*⟨(\d+), by decide⟩\s*,\s*(\(?-?\d+\)?)\s*\)", body
    )
    residue = re.sub(
        r"\(\s*⟨\d+, by decide⟩\s*,\s*\(?-?\d+\)?\s*\)", "", body
    )
    require(not re.search(r"\d", residue), f"unparsed numeric data in {name}: {residue!r}")
    return [(int(column), integer(exponent)) for column, exponent in entries]


def block(column: int) -> str:
    start = column // 1000 * 1000
    return f"R{start:05d}R{min(start + 1000, 92638):05d}"


ROOT_CERT_FAMILIES = {"ordinary", "large48463Ramified", "large48463Simple"}


def is_root_cert(entry: dict) -> bool:
    return entry["family"] in ROOT_CERT_FAMILIES


def local_name(entry: dict) -> str:
    if entry["family"] == "ordinary":
        return f"ordinary_{entry['retained']:05d}"
    return entry["family"]


def root_cert_reference(column: int, declaration: str) -> str:
    if column >= 92638:
        raise RuntimeError(f"root certificate has auxiliary column {column}")
    if column in (4899, 4900):
        declarations = {
            "rootCert": f"cert{column}",
            "ordinaryPrime": f"ordinaryPrime{column}_eq_cert",
            "ordinaryPrime_absNorm": f"ordinaryPrime{column}_absNorm",
        }
        require(declaration in declarations,
                f"unsupported large certificate declaration {declaration}")
        return f"Elkies28.NonScalar.Large48463RootCert.{declarations[declaration]}"
    if declaration not in ("rootCert", "ordinaryPrime", "ordinaryPrime_absNorm"):
        raise RuntimeError(f"unsupported root certificate declaration {declaration}")
    leaf = (f"ordinaryPrime_{column:05d}_absNorm" if declaration == "ordinaryPrime_absNorm"
            else f"{declaration}_{column:05d}")
    return f"Elkies28.NonScalar.GeneratedColumns.Blocks.{block(column)}.{leaf}"

def normalize_extensions(text: str, prefix: str, expected: list[int]) -> str:
    """Replace checked named Fin definitions by their literal representations."""
    definitions = re.findall(
        rf"^def {prefix}_ext_(\d+) : Fin 92641 := ⟨(\d+), by decide⟩$",
        text, re.M,
    )
    names = [int(name) for name, _ in definitions]
    require(len(names) == len(set(names)), f"{prefix}: duplicate extended definitions")
    require(set(names) == set(expected) and len(names) == len(expected),
            f"{prefix}: named ordinary Fin coverage mismatch")
    for name, value in definitions:
        require(int(name) == int(value),
                f"{prefix}: extended Fin name/value mismatch {name} != {value}")
    return re.sub(
        rf"\b{prefix}_ext_(\d+)\b",
        lambda match: f"⟨{int(match.group(1))}, by decide⟩",
        text,
    )


def audit(plan_path: Path, shard: Path, generator: Path) -> dict:
    plan = json.loads(plan_path.read_text())
    start, stop = plan["start"], plan["stop"]
    rows = plan["rows"]
    require(rows and [row["row"] for row in rows] == list(range(start, stop)),
            "plan row coverage is not contiguous")
    expected_names = {f"Row{row:05d}.lean" for row in range(start, stop)} | {"Interval.lean"}
    actual_names = {path.name for path in shard.glob("*.lean")}
    require(actual_names == expected_names,
            f"shard file set mismatch: missing={expected_names - actual_names}, "
            f"unexpected={actual_names - expected_names}")
    plan_hash, generator_hash = sha256(plan_path), sha256(generator)
    local_occurrences = 0
    ordinary_occurrences = 0
    used_blocks: set[str] = set()
    for row in rows:
        number = row["row"]
        prefix = f"row{number:05d}"
        path = shard / f"Row{number:05d}.lean"
        text = path.read_text()
        require(f"-- source-plan-sha256 {plan_hash}" in text,
                f"row {number}: wrong source-plan hash")
        require(f"-- generator-sha256 {generator_hash}" in text,
                f"row {number}: wrong generator hash")
        source_text = text
        expected_ordinary = [entry["retained"] for entry in row["scaledEntries"]
                             if is_root_cert(entry)]
        text = normalize_extensions(text, prefix, expected_ordinary)
        require(FORBIDDEN.search(text) is None, f"row {number}: forbidden construct")
        require("import NonScalar.ShardRowSupport" in text and
                "import NonScalar.ClassRowBridge" in text,
                f"row {number}: missing sparse-row decode bridge import")
        require("List.forall_iff_forall_mem" in text and
                f"simp only [{prefix}_scaled, List.Forall]" in text,
                f"row {number}: missing direct Forall local dispatcher")
        require(definition_integer(text, f"{prefix}_a") == row["a"],
                f"row {number}: a mismatch")
        require(definition_integer(text, f"{prefix}_b") == row["b"],
                f"row {number}: b mismatch")
        require(definition_integer(text, f"{prefix}_scaledNorm") == row["scaledNorm"],
                f"row {number}: scaled norm mismatch")
        expected_raw = [(entry["retained"], entry["exponent"])
                        for entry in row["rawEntries"]]
        expected_scaled = [(entry["retained"], entry["exponent"])
                           for entry in row["scaledEntries"]]
        require(definition_entries(text, f"{prefix}_signed") == expected_raw,
                f"row {number}: signed/raw matrix entries differ from plan")
        require(definition_entries(text, f"{prefix}_raw") == expected_raw,
                f"row {number}: extended raw entries differ from plan")
        require(definition_entries(text, f"{prefix}_scaled") == expected_scaled,
                f"row {number}: scaled entries differ from plan")
        require(f"def {prefix}_den : List (Fin 92641 × ℕ) := ShardRowSupport.shardDenominatorList" in text,
                f"row {number}: nonstandard denominator")
        require(f"FullData.A.row ⟨{number}, by decide⟩" in text and
                f"Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode {number})" in text and
                "Elkies28.NonScalar.ClassRowBridge.encodeSignedRow" in text,
                f"row {number}: missing actual matrix decode")
        expected_positions = [entry["retained"] for entry in row["scaledEntries"]
                              if is_root_cert(entry)]
        positions_text = re.search(
            rf"^def {prefix}_ordinaryPositions .*? := (\[.*?\])$", text, re.M | re.S
        )
        require(positions_text is not None, f"row {number}: missing ordinary positions")
        positions = [int(value) for value in re.findall(r"⟨(\d+), by decide⟩",
                                                       positions_text.group(1))]
        require(positions == expected_positions, f"row {number}: ordinary positions mismatch")
        certificates_text = re.search(
            rf"^def {prefix}_ordinaryCertificates : List RootCert := \[(.*?)\]$",
            text, re.M | re.S,
        )
        require(certificates_text is not None,
                f"row {number}: missing ordinary certificate list")
        certificate_references = re.findall(
            r"Elkies28\.NonScalar\.[A-Za-z0-9_.]+", certificates_text.group(1)
        )
        expected_references = [root_cert_reference(entry["retained"], "rootCert")
                               for entry in row["scaledEntries"] if is_root_cert(entry)]
        require(certificate_references == expected_references,
                f"row {number}: ordinary certificate order/references mismatch")
        for entry in row["scaledEntries"]:
            column, exponent = entry["retained"], entry["exponent"]
            name = local_name(entry)
            target = (rf"theorem {prefix}_{re.escape(name)}_dvd : "
                      rf"\(ClassRowFinal\.extendedPrime ⟨{column}, by decide⟩\)\.asIdeal "
                      rf"\^ {exponent} ∣")
            require(re.search(target, text) is not None,
                    f"row {number}: missing/exponent-mismatched local theorem {name}")
            local_occurrences += 1
            if is_root_cert(entry):
                ordinary_occurrences += 1
                require(f"simp only [{prefix}_ext_{column:05d}]" in source_text,
                        f"row {number}: missing named-Fin local reduction at {column}")
                if entry["family"] == "ordinary":
                    block_name = block(column)
                    used_blocks.add(block_name)
                    require(f"import NonScalar.GeneratedColumns.Blocks.{block_name}" in text,
                            f"row {number}: missing block import {block_name}")
                else:
                    require("import NonScalar.Large48463RootCert" in text,
                            f"row {number}: missing large root-certificate import")
                for declaration in ("rootCert", "ordinaryPrime", "ordinaryPrime_absNorm"):
                    qualified = root_cert_reference(column, declaration)
                    require(qualified in text,
                            f"row {number}: missing actual column reference {qualified}")
        norm_section = source_text.split(f"theorem {prefix}_scaled_absNorm", 1)[1].split(
            f"def {prefix}_certificate", 1
        )[0]
        for column in expected_ordinary:
            require(f"{prefix}_ext_{column:05d}" in norm_section,
                    f"row {number}: missing named-Fin norm reduction at {column}")
        for suffix in ("_scaled_pairwise", "_scaled_dvd", "_scaled_absNorm",
                       "_certificate", "_scaledFactorization", "_ordinaryPi"):
            require(f" {prefix}{suffix}" in text, f"row {number}: missing {suffix}")
        require(f"#print axioms {prefix}_ordinaryPi" in text,
                f"row {number}: missing axiom audit")
    interval = (shard / "Interval.lean").read_text()
    require(f"-- source-plan-sha256 {plan_hash}" in interval and
            f"-- generator-sha256 {generator_hash}" in interval,
            "interval: input hash mismatch")
    require(FORBIDDEN.search(interval) is None, "interval: forbidden construct")
    for number in range(start, stop):
        require(f"import NonScalar.GeneratedShards." in interval and
                f".Row{number:05d}" in interval,
                f"interval: missing row import {number}")
        require(re.search(rf"theorem row{number:05d}_ordinaryPiOn\s*:\s*"
                          rf"OrdinaryPiOn {number} {number + 1}", interval) is not None,
                f"interval: missing singleton {number}")
    require(re.search(rf"theorem ordinaryPiOn_{start}_{stop}\s*:\s*"
                      rf"OrdinaryPiOn {start} {stop}", interval) is not None,
            "interval: missing exact half-open aggregate")
    require("#print axioms ordinaryPiOn_" in interval, "interval: missing axiom audit")
    return {
        "start": start,
        "stop": stop,
        "rows": len(rows),
        "localOccurrences": local_occurrences,
        "ordinaryOccurrences": ordinary_occurrences,
        "usedBlocks": len(used_blocks),
        "planSha256": plan_hash,
        "generatorSha256": generator_hash,
        "status": "independent generation audit passed; Lean compilation still required",
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--shard", type=Path, required=True)
    parser.add_argument("--generator", type=Path,
                        default=ROOT / "scripts/non-scalar/generate_shard_rows.py")
    args = parser.parse_args()
    plan = args.plan.resolve()
    shard = args.shard.resolve()
    generator = args.generator.resolve()
    require(ROOT in plan.parents and ROOT in shard.parents and ROOT in generator.parents,
            "all inputs must be inside the checkout")
    require(plan.is_file() and shard.is_dir() and generator.is_file(),
            "missing plan/shard/generator")
    result = audit(plan, shard, generator)
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (RuntimeError, OSError, ValueError, KeyError) as error:
        raise SystemExit(f"SHARD AUDIT FAILED: {error}")
