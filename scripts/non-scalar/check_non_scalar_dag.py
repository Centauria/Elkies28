#!/usr/bin/env python3
"""Fail-closed, streaming audit of a completed packed non-scalar DAG.

This is a receipt/source/artifact audit, not independent Lean re-elaboration.
It never invokes Lean, Lake, the scheduler, the driver's receipt predicate, or a
source checker subprocess.  The current driver is used only to parse the frozen
environment and enumerate the expected DAG; every acceptance decision below is
recomputed from current bytes, receipt fields, dependency fingerprints, and
axiom-log text.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import sys
from typing import Any, Iterable

ROOT = Path(__file__).resolve().parents[2]
RECEIPT_SCHEMA = "elkies28-non-scalar-dag-receipt-v4"
ENVIRONMENT_SCHEMA = "elkies28-non-scalar-environment-v3-frozen-module-bundles"
CLOSURE_SCHEMA = "elkies28-project-import-closure-v3-resource-audit"
BUNDLE_SCHEMA = "elkies28-lean-module-artifact-bundle-v1"
BATCH_SCHEMA = "elkies28-non-scalar-batch-manifest-v1"
BATCH_MODE = "exact-standalone-row-body-concatenation-v1"
BATCH_BOUNDARY = "Source packaging only; no Lean compilation or proof verification performed."
PUBLICATION_SCHEMA = "elkies28-non-scalar-batch-source-publication-v1"
PUBLICATION_BOUNDARY = "Source publication only; no Lean compilation or proof verification performed."
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_IMPORTS = {"NonScalar.GeneratedColumns.All", "NonScalar.All"}
FORBIDDEN = re.compile(
    r"\b(?:axiom|sorry|admit|postulate|native_decide|unsafe|opaque|implemented_by)\b")
MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
IMPORT_RE = re.compile(r"(?m)^\s*import\s+(?:all\s+)?([A-Za-z0-9_'.]+)\s*$")
NAMESPACE_RE = re.compile(r"(?m)^\s*namespace\s+([A-Za-z0-9_.']+)\s*$")
AXIOM_REQUEST_RE = re.compile(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$")
AXIOM_DEPENDS_RE = re.compile(
    r"(?m)^\s*'?([A-Za-z0-9_.']+?)'?\s+depends on axioms:\s*\[([^]]*)\]")
AXIOM_NONE_RE = re.compile(
    r"(?m)^\s*'?([A-Za-z0-9_.']+?)'?\s+does not depend on any axioms\s*$")
HEARTBEAT_RE = re.compile(r"\bset_option\s+maxHeartbeats\b[^\n]*")
REC_DEPTH_RE = re.compile(
    r"(?m)^[ \t]*set_option[ \t]+maxRecDepth[ \t]+([0-9]+)([ \t]+in)?[ \t]*$")
REC_DEPTH_ANY_RE = re.compile(r"\bset_option\s+maxRecDepth\b[^\n]*")
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
PART_RE = re.compile(r"(?:\.part|\.partial|\.tmp|\.temp)(?:\.|$)", re.IGNORECASE)
PUBLICATION_KEYS = (
    "schema", "canonicalPath", "rootRelativePath", "module", "coverage",
    "batchSha256", "manifestSha256", "sourceAfterSha256", "privateBatchPath",
    "privateManifestPath", "proofBoundary", "sourceBindingDigest",
    "batchGeneratorSha256", "sourcePlanSha256", "rowGeneratorSha256",
    "rowCheckerSha256", "independentAudit", "artifactPolicy",
)


class AuditError(RuntimeError):
    """Any missing, extra, stale, malformed, or mismatched evidence."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AuditError(message)


def canonical_bytes(value: Any) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True, allow_nan=False).encode("utf-8")


def canonical_line(value: Any) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False, allow_nan=False).encode("utf-8") + b"\n"


def digest_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def digest_value(value: Any) -> str:
    return digest_bytes(canonical_bytes(value))


def checked_sha(value: Any, label: str) -> str:
    require(type(value) is str and HEX64_RE.fullmatch(value) is not None,
            f"{label} is not lowercase SHA-256")
    return value


def regular_stat(path: Path, label: str = "file") -> os.stat_result:
    try:
        info = os.lstat(path)
    except FileNotFoundError as error:
        raise AuditError(f"missing {label}: {path}") from error
    require(stat.S_ISREG(info.st_mode) and not stat.S_ISLNK(info.st_mode),
            f"{label} is not a non-symlink regular file: {path}")
    return info


def stable_read(before: os.stat_result, after: os.stat_result) -> bool:
    fields = ("st_dev", "st_ino", "st_mode", "st_nlink", "st_size",
              "st_mtime_ns", "st_uid", "st_gid")
    return all(getattr(before, name) == getattr(after, name) for name in fields)


def stable_read_sequence(observations: tuple[os.stat_result, ...]) -> bool:
    """Atime and ctime are irrelevant to the byte/hash audit."""
    return bool(observations) and all(stable_read(observations[0], current)
                                      for current in observations[1:])


def read_regular(path: Path, label: str = "file") -> bytes:
    before = regular_stat(path, label)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    descriptor = os.open(path, flags)
    try:
        opened = os.fstat(descriptor)
        require(stat.S_ISREG(opened.st_mode) and
                (opened.st_dev, opened.st_ino) == (before.st_dev, before.st_ino),
                f"{label} changed while opening: {path}")
        with os.fdopen(descriptor, "rb", closefd=False) as stream:
            data = stream.read()
        after = os.fstat(descriptor)
    finally:
        os.close(descriptor)
    current = regular_stat(path, label)
    require(stable_read_sequence((before, opened, after, current)),
            f"{label} changed while being read: {path}")
    return data


def sha256_file(path: Path, label: str = "file") -> str:
    before = regular_stat(path, label)
    descriptor = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    try:
        opened = os.fstat(descriptor)
        require(stat.S_ISREG(opened.st_mode) and
                (opened.st_dev, opened.st_ino) == (before.st_dev, before.st_ino),
                f"{label} changed while opening: {path}")
        with os.fdopen(descriptor, "rb", closefd=False) as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        after = os.fstat(descriptor)
    finally:
        os.close(descriptor)
    current = regular_stat(path, label)
    require(stable_read_sequence((before, opened, after, current)),
            f"{label} changed while being hashed: {path}")
    return digest


def unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key: {key}")
        result[key] = value
    return result


def load_json(path: Path, label: str = "JSON") -> tuple[dict[str, Any], str]:
    raw = read_regular(path, label)
    try:
        value = json.loads(raw, object_pairs_hook=unique_object,
                           parse_constant=lambda token: (_ for _ in ()).throw(
                               AuditError(f"non-finite JSON number: {token}")))
    except json.JSONDecodeError as error:
        raise AuditError(f"invalid {label} JSON {path}: {error}") from error
    require(type(value) is dict, f"{label} is not an object: {path}")
    return value, digest_bytes(raw)


def module_path(root: Path, module: str, suffix: str = ".olean") -> Path:
    require(MODULE_RE.fullmatch(module) is not None, f"invalid module: {module!r}")
    return root / (module.replace(".", "/") + suffix)


def strip_lean(text: str) -> str:
    """Elide nested comments and string/character payloads, retaining newlines."""
    out: list[str] = []
    index = 0
    depth = 0
    line = False
    string = False
    character = False
    while index < len(text):
        if line:
            if text[index] == "\n":
                line = False
                out.append("\n")
            else:
                out.append(" ")
            index += 1
        elif depth:
            if text.startswith("/-", index):
                depth += 1
                out.extend("  ")
                index += 2
            elif text.startswith("-/", index):
                depth -= 1
                out.extend("  ")
                index += 2
            else:
                out.append("\n" if text[index] == "\n" else " ")
                index += 1
        elif string or character:
            char = text[index]
            out.append("\n" if char == "\n" else " ")
            index += 1
            if char == "\\" and index < len(text):
                out.append("\n" if text[index] == "\n" else " ")
                index += 1
            elif string and char == '"':
                string = False
            elif character and char == "'":
                character = False
        elif text.startswith("--", index):
            line = True
            out.extend("  ")
            index += 2
        elif text.startswith("/-", index):
            depth = 1
            out.extend("  ")
            index += 2
        elif text[index] == '"':
            string = True
            out.append(text[index])
            index += 1
        elif text[index] == "'" and index + 2 < len(text) and text[index + 2] == "'":
            character = True
            out.append(text[index])
            index += 1
        else:
            out.append(text[index])
            index += 1
    require(depth == 0 and not string and not character,
            "unterminated Lean comment/string/character")
    return "".join(out)


@dataclass(frozen=True)
class SourceInfo:
    sha256: str
    imports: tuple[str, ...]
    namespaces: tuple[str, ...]
    requests: tuple[str, ...]
    rec_depths: tuple[tuple[int, int, bool], ...]


def audit_source(path: Path, expected_sha: str | None = None, *,
                 allow_heartbeat: bool = False) -> SourceInfo:
    raw = read_regular(path, "Lean source")
    actual = digest_bytes(raw)
    if expected_sha is not None:
        require(actual == checked_sha(expected_sha, "source SHA"),
                f"source content hash mismatch: {path}")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as error:
        raise AuditError(f"non-UTF-8 Lean source: {path}") from error
    code = strip_lean(text)
    require(FORBIDDEN.search(code) is None, f"forbidden proof construct: {path}")
    imports = tuple(IMPORT_RE.findall(code))
    require(not FORBIDDEN_IMPORTS.intersection(imports), f"forbidden import: {path}")
    if not allow_heartbeat:
        require(HEARTBEAT_RE.search(code) is None, f"heartbeat override: {path}")
    depth_lines = REC_DEPTH_ANY_RE.findall(code)
    depths = REC_DEPTH_RE.finditer(code)
    parsed = tuple((code.count("\n", 0, match.start()) + 1,
                    int(match.group(1)), bool(match.group(2))) for match in depths)
    require(len(depth_lines) == len(parsed), f"nonliteral maxRecDepth: {path}")
    require(all(value > 0 for _, value, _ in parsed), f"invalid maxRecDepth: {path}")
    return SourceInfo(actual, imports, tuple(NAMESPACE_RE.findall(code)),
                      tuple(AXIOM_REQUEST_RE.findall(code)), parsed)


def local_depths(info: SourceInfo) -> list[dict[str, Any]]:
    return [{"line": line, "value": value,
             "scope": "declaration" if local else "source-section"}
            for line, value, local in info.rec_depths]


def binding(module: str, path: Path) -> dict[str, Any]:
    info = regular_stat(path, "artifact")
    actual = sha256_file(path, "artifact")
    after = regular_stat(path, "artifact")
    signature = [after.st_dev, after.st_ino, after.st_mode, after.st_nlink,
                 after.st_size, after.st_mtime_ns, after.st_ctime_ns]
    require(signature[4] == info.st_size, f"artifact size changed: {path}")
    result = {"namespace": module, "path": str(path), "stat": signature,
              "statSignature": signature, "size": after.st_size,
              "sizeBytes": after.st_size, "sha256": actual}
    result["bindingDigest"] = digest_value(result)
    return result


def artifact_bundle(module: str, primary: Path) -> dict[str, Any]:
    primary = primary.resolve()
    require(primary.name.endswith(".olean"), f"wrong primary artifact: {primary}")
    base = primary.with_suffix("")
    paths: list[Path] = []
    for candidate in sorted(primary.parent.iterdir(), key=lambda item: item.name):
        if not candidate.name.startswith(base.name + "."):
            continue
        regular_stat(candidate, "bundle member")
        require(PART_RE.search(candidate.name) is None,
                f"partial file in artifact bundle: {candidate}")
        paths.append(candidate)
    require(primary in paths, f"missing primary artifact: {primary}")
    files = [{**binding(module, path), "relativePath": path.name} for path in paths]
    result = {"schema": BUNDLE_SCHEMA, "module": module, "primary": str(primary),
              "primarySha256": next(item["sha256"] for item in files
                                    if Path(item["path"]) == primary),
              "files": files}
    result["bundleDigest"] = digest_value({"module": module, "files": files})
    return result


def require_complete_bundle(bundle: dict[str, Any], module: str) -> None:
    base = module.rsplit(".", 1)[-1]
    names = {item["relativePath"] for item in bundle["files"]}
    required = {base + suffix for suffix in
                (".olean", ".ilean", ".olean.server", ".olean.private")}
    require(required <= names, f"incomplete final .olean/.ilean/server/private bundle: {module}")


def receipt_name(identifier: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]", "__", identifier) + ".json"


def temporary_directory(artifact_root: Path, job: Any) -> Path:
    final = Path(job.output).resolve()
    token = digest_value({"id": job.id, "module": job.module, "output": str(final)})[:20]
    return artifact_root / ".non-scalar-part" / token


def expected_fingerprint(job: Any, environment: Any, driver_sha: str,
                         dependencies: dict[str, str], closure_digest: str | None) -> str:
    return digest_value({
        "schema": RECEIPT_SCHEMA, "driverSha256": driver_sha,
        "id": job.id, "kind": job.kind, "module": job.module,
        "source": job.source, "output": job.output, "command": job.command,
        "staticInputs": job.static_inputs, "outputs": job.outputs,
        "action": job.action, "actionData": job.action_data,
        "dependencies": dependencies,
        "environmentManifestSha256": environment.manifest_sha256,
        "sharedArtifactDigest": environment.shared_digest,
        "projectClosureDigest": closure_digest,
    })


def expected_environment(environment: Any) -> dict[str, Any]:
    capture = environment.data["capturedLakeEnvironment"]
    toolchain = environment.data["toolchain"]
    return {
        "schema": ENVIRONMENT_SCHEMA, "manifest": str(environment.path),
        "manifestSha256": sha256_file(environment.path, "environment manifest"),
        "capturedLeanPathFile": str(environment.captured_path_file),
        "capturedLeanPathFileSha256": sha256_file(environment.captured_path_file),
        "capturedLeanPath": environment.captured_lean_path,
        "runtimeCapturedLeanPath": os.pathsep.join(environment.runtime_captured_lean_path),
        "effectiveLeanPath": environment.lean_path,
        "unifiedArtifactRoot": str(environment.artifact_root),
        "leanExecutable": str(environment.lean_executable),
        "leanExecutableSha256": sha256_file(environment.lean_executable),
        "leanVersion": capture["leanVersion"],
        "sharedArtifactDigest": environment.shared_digest,
        "workspace": str(environment.workspace),
    }


def audit_axioms(source: Path, log: Path, action_data: dict[str, Any],
                 info: SourceInfo) -> list[dict[str, Any]]:
    requests = action_data.get("expectedAxiomRequests")
    targets = action_data.get("expectedAxiomTargets")
    namespaces = action_data.get("expectedSourceNamespaces")
    if namespaces is None:
        namespace = action_data.get("expectedSourceNamespace")
        namespaces = [namespace] if namespace else []
    require(type(requests) is list and type(targets) is list and requests and
            len(requests) == len(targets) and len(set(targets)) == len(targets),
            f"missing/duplicate exact axiom expectations: {source}")
    require(list(info.requests) == requests and list(info.namespaces) == namespaces,
            f"source axiom requests/namespaces differ from DAG: {source}")
    text = read_regular(log, "Lean log").decode("utf-8", errors="strict")
    events: list[tuple[int, str, list[str]]] = []
    for match in AXIOM_DEPENDS_RE.finditer(text):
        axioms = [item.strip() for item in match.group(2).split(",") if item.strip()]
        require(set(axioms) <= ALLOWED_AXIOMS,
                f"forbidden axiom for {match.group(1)}: {axioms}")
        events.append((match.start(), match.group(1).strip("'"), axioms))
    for match in AXIOM_NONE_RE.finditer(text):
        events.append((match.start(), match.group(1).strip("'"), []))
    events.sort(key=lambda item: item[0])
    require([name for _, name, _ in events] == targets,
            f"ordered fully-qualified axiom reports differ from DAG: {log}")
    return [{"theorem": request, "leanName": target, "axioms": axioms}
            for request, target, (_, _, axioms) in zip(requests, targets, events)]


def balanced_terms(children: list[tuple[int, int, str]]) -> tuple[list[str], str]:
    require(bool(children), "empty aggregate")
    level = children[:]
    lines: list[str] = []
    serial = 0
    while len(level) > 1:
        following = []
        for index in range(0, len(level), 2):
            if index + 1 == len(level):
                following.append(level[index])
                continue
            left, right = level[index], level[index + 1]
            require(left[1] == right[0], "aggregate child gap")
            name = f"h{left[0]}_{right[1]}_{serial}"
            serial += 1
            lines += [f"  have {name} : OrdinaryPiOn {left[0]} {right[1]} :=",
                      f"    ordinaryPiOn_concat {left[2]} {right[2]}"]
            following.append((left[0], right[1], name))
        level = following
    return lines, level[0][2]


def expected_aggregate_source(job: Any) -> bytes:
    data = job.action_data
    start, stop = data["start"], data["stop"]
    children = [tuple(child) for child in data["children"]]
    require(children and children[0][0] == start and children[-1][1] == stop and
            all(left[1] == right[0] for left, right in zip(children, children[1:])),
            f"aggregate coverage mismatch: {job.id}")
    batch_interval = data.get("aggregateKind") == "batch-interval"
    proof_children = children
    imports = list(data["imports"])
    if batch_interval:
        batches = [tuple(item) for item in data["batches"]]
        require(imports == [item[2] for item in batches], "BatchInterval import ledger mismatch")
        shard = f"R{start:06d}R{stop:06d}"
        expected_children = []
        for left, right, module in batches:
            require(module == f"NonScalar.GeneratedShards.{shard}.Batch{left:06d}{right:06d}",
                    "foreign Batch import")
            expected_children.extend(
                (row, row + 1,
                 f"Elkies28.NonScalar.GeneratedShards.{shard}.Row{row:05d}.row{row:05d}_ordinaryPi")
                for row in range(left, right))
        require(children == expected_children, "BatchInterval row ledger mismatch")
        require(job.module == f"NonScalar.GeneratedShards.{shard}.BatchInterval",
                "wrong BatchInterval module")
        require(all(".Row" not in name for name in imports),
                "BatchInterval imports individual Rows")
        proof_children = [
            (left, right, f"(ordinaryPiOn_singleton ⟨{left}, by decide⟩ {children[index][2]})")
            for index, (left, right, _) in enumerate(children)]
    proof, final = balanced_terms(proof_children)
    lines = ["-- Generated by scripts/non-scalar/drive_non_scalar.py; do not edit.",
             "-- Exact bounded aggregate over prepared column intervals."]
    lines += [f"import {name}" for name in ["NonScalar.OrdinaryPiOn", *imports]]
    lines += ["", f"namespace {data['namespace']}", "", "open Elkies28.NonScalar", "",
              f"theorem {data['theorem']} : OrdinaryPiOn {start} {stop} := by"]
    lines += proof + [f"  exact {final}", "", f"#print axioms {data['theorem']}",
                      "", f"end {data['namespace']}", ""]
    text = "\n".join(lines)
    require(FORBIDDEN.search(strip_lean(text)) is None, "forbidden aggregate construct")
    return text.encode("utf-8")


def relative_path(path: Path, root: Path) -> str:
    try:
        return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError as error:
        raise AuditError(f"path escapes repository root: {path}") from error


def build_expected_batch(job: Any, environment: Any) -> dict[str, Any]:
    """Independently rerender one packed Batch without running either checker."""
    data = job.action_data
    start, stop = data["start"], data["stop"]
    leaf_start, leaf_stop = data["leafStart"], data["leafStop"]
    require(data["batchSize"] > 0 and start == leaf_start +
            ((start - leaf_start) // data["batchSize"]) * data["batchSize"] and
            (start - leaf_start) % data["batchSize"] == 0 and
            stop == min(start + data["batchSize"], leaf_stop),
            f"invalid Batch interval: {job.id}")
    root = environment.root
    plan_path = Path(data["planPath"])
    rows_path = Path(data["rowsPath"])
    plan, _ = load_json(plan_path, "source plan")
    plan_raw = read_regular(plan_path, "source plan")
    plan_sha = digest_bytes(plan_raw)
    require(plan.get("schema") == "elkies28-non-scalar-source-plan-v1" and
            plan.get("start") == leaf_start and plan.get("stop") == leaf_stop and
            plan.get("rowNumbers") == list(range(leaf_start, leaf_stop)) and
            [row.get("row") for row in plan.get("rows", [])] == list(range(leaf_start, leaf_stop)) and
            plan.get("summary", {}).get("rowCount") == leaf_stop - leaf_start,
            f"source plan coverage mismatch: {job.id}")
    planner = root / "scripts/non-scalar/shard_plan.py"
    replay = root / "scripts/non-scalar/replay_data.py"
    require(plan.get("generatorSha256") == sha256_file(planner) and
            plan.get("replayDataSha256") == sha256_file(replay),
            f"planner/replay binding mismatch: {job.id}")
    sources = plan.get("sources")
    require(type(sources) is dict and sources, f"missing raw-source pins: {job.id}")
    for name, expected in sources.items():
        raw = root / ".scratch/non-scalar-pilot/input" / name
        require(sha256_file(raw, "pinned raw source") == checked_sha(expected, "raw source SHA"),
                f"raw source changed: {name}")
    tool_paths = {
        "rowGenerator": root / "scripts/non-scalar/generate_shard_rows.py",
        "rowChecker": root / "scripts/non-scalar/check_shard_rows.py",
        "batchGenerator": root / "scripts/non-scalar/generate_non_scalar_batch.py",
        "publisher": root / "scripts/non-scalar/batch_publication.py",
        "independentChecker": root / "scripts/non-scalar/check_non_scalar_batch.py",
    }
    pin_keys = {"rowGenerator": "expectedGeneratorSha256", "rowChecker": "expectedCheckerSha256",
                "batchGenerator": "expectedBatchGeneratorSha256", "publisher": "expectedPublisherSha256",
                "independentChecker": "expectedIndependentCheckerSha256"}
    for key, path in tool_paths.items():
        require(Path(data[key]) == path and sha256_file(path) == data[pin_keys[key]] ==
                job.static_inputs[str(path)], f"Batch tool pin mismatch: {key}")
    generator_sha = data["expectedGeneratorSha256"]
    checker_sha = data["expectedCheckerSha256"]
    batch_generator_sha = data["expectedBatchGeneratorSha256"]
    shard = f"R{leaf_start:06d}R{leaf_stop:06d}"
    module = f"NonScalar.GeneratedShards.{shard}.Batch{start:06d}{stop:06d}"
    filename = f"Batch{start:06d}{stop:06d}.lean"
    require(data["batchModule"] == module, f"Batch module mismatch: {job.id}")
    selected = []
    all_imports: set[str] = set()
    for row in range(start, stop):
        path = rows_path / f"Row{row:05d}.lean"
        source = read_regular(path, "Row source")
        header = ("-- Generated by scripts/non-scalar/generate_shard_rows.py; do not edit.\n"
                  f"-- source-plan-sha256 {plan_sha}\n"
                  f"-- generator-sha256 {generator_sha}\n").encode("ascii")
        require(source.startswith(header), f"row {row}: source header mismatch")
        cursor = len(header)
        imports: list[str] = []
        import_pattern = re.compile(rb"import ([A-Za-z0-9_.]+)\n")
        while True:
            match = import_pattern.match(source, cursor)
            if match is None:
                break
            name = match.group(1).decode("ascii")
            require(name not in FORBIDDEN_IMPORTS and
                    not name.startswith("NonScalar.GeneratedShards.") and name not in imports,
                    f"row {row}: forbidden/duplicate import")
            imports.append(name)
            all_imports.add(name)
            cursor = match.end()
        require(imports and source[cursor:cursor + 1] == b"\n", f"row {row}: import boundary")
        body_offset = cursor + 1
        body = source[body_offset:]
        namespace = f"Elkies28.NonScalar.GeneratedShards.{shard}.Row{row:05d}"
        theorem = f"row{row:05d}_ordinaryPi"
        declaration = f"theorem {theorem} :".encode()
        request = f"#print axioms {theorem}".encode()
        require(source.startswith(f"namespace {namespace}\n".encode(), body_offset) and
                body.endswith(b"\n" + request + b"\n\nend\n") and
                body.count(declaration) == body.count(request) == 1 and
                len(re.findall(rb"^#print[ \t]+axioms\b", body, re.M)) == 1,
                f"row {row}: theorem/axiom/tail layout mismatch")
        audit_source(path, digest_bytes(source))
        depth_any = re.findall(rb"^[ \t]*set_option[ \t]+maxRecDepth\b.*$", body, re.M)
        depth_literal = re.findall(rb"^set_option maxRecDepth ([0-9]+)$", body, re.M)
        require(len(depth_any) == len(depth_literal) == 1 and int(depth_literal[0]) > 0,
                f"row {row}: maxRecDepth mismatch")
        declarations = re.findall(rb"^(?:def|theorem) ([A-Za-z0-9_']+)", body, re.M)
        require(declarations and len(declarations) == len(set(declarations)) and
                all(name.decode().startswith(f"row{row:05d}_") for name in declarations),
                f"row {row}: declaration namespace mismatch")
        selected.append({"row": row, "path": path, "source": source, "header": header,
                         "body": body, "bodyOffset": body_offset, "namespace": namespace,
                         "theorem": theorem, "declaration": declaration,
                         "depth": int(depth_literal[0])})
    imports = sorted(all_imports)
    prefix = ("-- Generated by scripts/non-scalar/generate_non_scalar_batch.py; do not edit.\n"
              f"-- batch-manifest-schema {BATCH_SCHEMA}\n-- mode {BATCH_MODE}\n"
              f"-- source-plan-sha256 {plan_sha}\n-- row-generator-sha256 {generator_sha}\n"
              f"-- row-checker-sha256 {checker_sha}\n"
              f"-- batch-generator-sha256 {batch_generator_sha}\n"
              f"-- batch-module {module}\n-- rows [{start},{stop})\n"
              f"-- {BATCH_BOUNDARY}\n").encode("ascii")
    prefix += b"".join(f"import {name}\n".encode("ascii") for name in imports) + b"\n"
    batch = bytearray(prefix)
    manifest_rows = []
    for item in selected:
        row, body = item["row"], item["body"]
        block_offset = len(batch)
        batch.extend(f"-- batch-row {row}\n".encode("ascii"))
        batch.extend(item["header"])
        body_offset = len(batch)
        batch.extend(body)
        terminator = f"end {item['namespace']}\n".encode("ascii")
        terminator_offset = len(batch)
        batch.extend(terminator + b"\n")
        require(bytes(batch).count(body) == 1, f"row {row}: non-unique packed body")
        theorem_in_body = body.index(item["declaration"])
        manifest_rows.append({
            "row": row,
            "source": {"path": relative_path(item["path"], root),
                       "bytes": len(item["source"]), "sha256": digest_bytes(item["source"])},
            "sourceBody": {"offset": item["bodyOffset"], "bytes": len(body),
                           "sha256": digest_bytes(body)},
            "batchRowBlock": {"offset": block_offset},
            "batchBody": {"offset": body_offset, "bytes": len(body),
                          "sha256": digest_bytes(body)},
            "namespace": item["namespace"],
            "namespaceTerminator": {"offset": terminator_offset, "bytes": len(terminator),
                                    "sha256": digest_bytes(terminator), "text": terminator.decode()},
            "ordinaryPi": {"name": item["theorem"],
                           "fqName": f"{item['namespace']}.{item['theorem']}",
                           "sourceOffset": item["bodyOffset"] + theorem_in_body,
                           "batchOffset": body_offset + theorem_in_body,
                           "axiomRequest": f"#print axioms {item['theorem']}"},
            "resourceSettings": {"maxRecDepth": item["depth"]},
        })
    batch_bytes = bytes(batch)
    manifest = {
        "schema": BATCH_SCHEMA, "schemaVersion": 1, "mode": BATCH_MODE,
        "proofBoundary": BATCH_BOUNDARY,
        "canonicalJson": "UTF-8; sort keys; separators=(',',':'); one final LF; no timestamps",
        "coverage": {"start": start, "stop": stop, "rowCount": stop - start,
                     "rowNumbers": list(range(start, stop))},
        "sourcePlanInterval": {"start": leaf_start, "stop": leaf_stop,
                               "rowCount": leaf_stop - leaf_start, "shard": shard},
        "bindings": {
            "sourcePlan": {"path": relative_path(plan_path, root), "sha256": plan_sha,
                           "schema": plan["schema"], "plannerPath": relative_path(planner, root),
                           "plannerSha256": plan["generatorSha256"],
                           "replayDataPath": relative_path(replay, root),
                           "replayDataSha256": plan["replayDataSha256"],
                           "rawSourceSha256": sources},
            "rowGenerator": {"path": relative_path(tool_paths["rowGenerator"], root),
                             "sha256": generator_sha},
            "rowChecker": {"path": relative_path(tool_paths["rowChecker"], root),
                           "sha256": checker_sha},
            "batchGenerator": {"path": relative_path(tool_paths["batchGenerator"], root),
                               "sha256": batch_generator_sha},
        },
        "imports": imports,
        "importPolicy": "Sorted union only; no NonScalar.All, Row, Batch, or cross-batch proof imports.",
        "namespacePolicy": ("Each exact body retains its original qualified Row namespace, noncomputable section, "
                            "declarations, options and axiom request. Append only 'end <original Row namespace>\\n' "
                            "after its unqualified section end, replacing standalone EOF namespace closure."),
        "batch": {"module": module, "path": filename, "bytes": len(batch_bytes),
                  "sha256": digest_bytes(batch_bytes)},
        "rows": manifest_rows,
    }
    manifest_bytes = canonical_line(manifest)
    private = Path(data["privateDirectory"])
    require(private.is_dir() and not private.is_symlink() and
            {entry.name for entry in private.iterdir()} == {filename, "BatchManifest.json"},
            f"private Batch directory is not exactly the source/manifest pair: {private}")
    private_source = private / filename
    private_manifest = private / "BatchManifest.json"
    canonical = Path(data["canonicalSource"])
    actual_private = read_regular(private_source, "private Batch")
    actual_canonical = read_regular(canonical, "canonical Batch")
    actual_manifest = read_regular(private_manifest, "Batch manifest")
    require(actual_private == batch_bytes and actual_canonical == batch_bytes and
            actual_manifest == manifest_bytes,
            "Batch/private/publication bytes differ from independent rendering: "
            f"{job.id}: expected batch/manifest {digest_bytes(batch_bytes)}/{digest_bytes(manifest_bytes)}; "
            f"actual private/canonical/manifest {digest_bytes(actual_private)}/"
            f"{digest_bytes(actual_canonical)}/{digest_bytes(actual_manifest)}")
    audit_source(canonical, digest_bytes(batch_bytes))
    audit = {"schema": BATCH_SCHEMA, "coverage": manifest["coverage"],
             "batchSha256": digest_bytes(batch_bytes), "manifestSha256": digest_bytes(manifest_bytes),
             "rowCount": stop - start, "imports": len(imports), "proofBoundary": BATCH_BOUNDARY}
    stable = {"schema": PUBLICATION_SCHEMA, "canonicalPath": str(canonical),
              "rootRelativePath": relative_path(canonical, root), "module": module,
              "coverage": manifest["coverage"], "batchSha256": digest_bytes(batch_bytes),
              "manifestSha256": digest_bytes(manifest_bytes),
              "sourceAfterSha256": digest_bytes(batch_bytes),
              "privateBatchPath": str(private_source), "privateManifestPath": str(private_manifest),
              "proofBoundary": PUBLICATION_BOUNDARY}
    publication = {**stable, "sourceBindingDigest": digest_bytes(canonical_line(stable)),
                   "sourceAfterBytes": len(batch_bytes), "batchGeneratorSha256": batch_generator_sha,
                   "sourcePlanSha256": plan_sha, "rowGeneratorSha256": generator_sha,
                   "rowCheckerSha256": checker_sha, "independentAudit": audit,
                   "artifactPolicy": "one Batch module source only; no row oleans or row receipts"}
    record = {"schema": "elkies28-non-scalar-batch-generation-receipt-v1",
              "batchModule": module, "canonicalSource": str(canonical),
              "privateBatchSource": str(private_source), "privateManifest": str(private_manifest),
              "coverage": manifest["coverage"], "expectedAxiomTargets": data["expectedAxiomTargets"],
              "sourcePlanSha256": plan_sha, "batchSourceSha256": digest_bytes(batch_bytes),
              "batchManifestSha256": digest_bytes(manifest_bytes),
              "rowGeneratorSha256": generator_sha, "rowCheckerSha256": checker_sha,
              "batchGeneratorSha256": batch_generator_sha,
              "publisherSha256": data["expectedPublisherSha256"],
              "independentCheckerSha256": data["expectedIndependentCheckerSha256"]}
    return {"record": record, "publication": publication, "coverage": (start, stop)}


def check_batch_receipt(job: Any, receipt: dict[str, Any], environment: Any) -> tuple[int, int]:
    expected = build_expected_batch(job, environment)
    stored = receipt.get("batchGeneration")
    require(type(stored) is dict, f"missing Batch generation receipt: {job.id}")
    for key, value in expected["record"].items():
        require(stored.get(key) == value, f"Batch generation receipt mismatch: {job.id}: {key}")
    require(set(stored) == set(expected["record"]) | {"publication", "publicationBinding"},
            f"extra/missing Batch generation fields: {job.id}")
    publication = stored.get("publication")
    require(type(publication) is dict, f"missing publication receipt: {job.id}")
    for key, value in expected["publication"].items():
        require(publication.get(key) == value, f"publication mismatch: {job.id}: {key}")
    before_sha = publication.get("sourceBeforeSha256")
    before_bytes = publication.get("sourceBeforeBytes")
    require((before_sha is None and before_bytes is None) or
            (type(before_bytes) is int and before_bytes >= 0 and
             checked_sha(before_sha, "source-before SHA") == expected["publication"]["batchSha256"]),
            f"invalid source-before binding: {job.id}")
    require(publication.get("sourceState") in {"newly-created", "already-identical"} and
            type(publication.get("sourceCreated")) is bool,
            f"invalid publication state: {job.id}")
    require(stored.get("publicationBinding") == {key: publication[key] for key in PUBLICATION_KEYS},
            f"publication binding digest/projection mismatch: {job.id}")
    return expected["coverage"]


@dataclass
class Config:
    root: Path
    work_dir: Path
    build_root: Path
    environment_manifest: Path
    start: int = 0
    stop: int = 133640
    batch_size: int = 100
    lean_gib: int = 8
    driver: Path = ROOT / "scripts/non-scalar/drive_non_scalar.py"


class Verifier:
    def __init__(self, config: Config):
        self.config = config
        self.counts: Counter[str] = Counter()
        self.classes: Counter[str] = Counter()
        self.fingerprints: dict[str, str] = {}
        self.batch_coverage: list[tuple[int, int]] = []
        self.aggregate_coverage: list[tuple[int, int]] = []
        self.final_receipt_sha = ""
        self.final_reports: list[dict[str, Any]] = []

    def _load_driver(self) -> tuple[Any, str]:
        path = self.config.driver.resolve()
        before = sha256_file(path, "driver")
        name = f"_non_scalar_untrusted_driver_{before[:16]}"
        spec = importlib.util.spec_from_file_location(name, path)
        require(spec is not None and spec.loader is not None, "cannot load driver parser")
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
        require(sha256_file(path, "driver") == before, "driver changed during import")
        return module, before

    def _common_receipt(self, job: Any, receipt: dict[str, Any], fingerprint: str,
                        dependencies: dict[str, str], environment: Any,
                        expected_env: dict[str, Any], driver_sha: str) -> None:
        require(receipt.get("schema") == RECEIPT_SCHEMA and
                receipt.get("driverSha256") == driver_sha and
                receipt.get("id") == job.id and receipt.get("kind") == job.kind and
                receipt.get("module") == job.module and
                receipt.get("fingerprint") == fingerprint and
                receipt.get("dependencies") == dependencies,
                f"stale/mismatched receipt identity, driver, fingerprint, or dependencies: {job.id}")
        require(receipt.get("status") == "rc0" and receipt.get("returnCode") == 0 and
                receipt.get("processReturnCode") == 0 and receipt.get("timedOut") is False and
                receipt.get("processGroupKilled") is False and receipt.get("error") is None,
                f"unsuccessful/incomplete receipt: {job.id}")
        require(receipt.get("environment") == expected_env == environment.environment_provenance,
                f"environment provenance mismatch: {job.id}")
        require(receipt.get("reserveGiB") == job.reserve_gib and
                receipt.get("allowedAxioms") == sorted(ALLOWED_AXIOMS),
                f"resource reservation/axiom policy mismatch: {job.id}")
        expected_log = self.config.work_dir / "logs" / (receipt_name(job.id)[:-5] + ".log")
        require(Path(receipt.get("log", "")) == expected_log, f"wrong log path: {job.id}")
        if job.kind == "internal":
            require(receipt.get("command") == [] and receipt.get("core") is None and
                    receipt.get("timeoutSeconds") is None and receipt.get("logSha256") is None and
                    receipt.get("leanPath") is None and receipt.get("resourcePolicy") is None,
                    f"internal process/policy fields are not empty: {job.id}")
        else:
            require(receipt.get("timeoutSeconds") == 900,
                    f"non-fixed 900-second timeout: {job.id}")
            require(sha256_file(expected_log, "job log") == receipt.get("logSha256"),
                    f"missing/stale job log: {job.id}")
        if not job.is_lean:
            require(receipt.get("command") == job.command and receipt.get("core") is None and
                    receipt.get("projectClosureDigest") is None and
                    receipt.get("projectClosureRecord") is None and
                    receipt.get("projectClosureRecord") is None and
                    receipt.get("sourceResourceSettings") is None and
                    receipt.get("projectModuleCount") is None and
                    receipt.get("externalArtifactIdCount") is None and
                    receipt.get("leanSourceStaging") is None and
                    receipt.get("axiomReports") is None and receipt.get("axiomAuditPassed") is False,
                    f"non-Lean receipt contains Lean acceptance evidence: {job.id}")
            require(receipt.get("leanOutput") == {"temporaryOutput": None, "temporaryBinding": None,
                    "temporaryArtifactBundle": None, "finalOutput": None, "finalBinding": None,
                    "finalArtifactBundle": None}, f"non-Lean output evidence is not empty: {job.id}")
        maps = (("inputSha256", set(job.runtime_inputs)),
                ("staticInputSha256", set(job.static_inputs)),
                ("outputSha256", None if job.is_lean else set(job.outputs)))
        for key, expected_names in maps:
            records = receipt.get(key)
            require(type(records) is dict, f"{key} is not an object: {job.id}")
            if expected_names is not None:
                require(set(records) == expected_names, f"missing/extra {key} entries: {job.id}")
            for name, expected in records.items():
                require(sha256_file(Path(name), key) == checked_sha(expected, key),
                        f"current bytes differ from {key}: {job.id}: {name}")
        require(set(receipt["staticInputSha256"]) == set(job.static_inputs),
                f"static input set mismatch: {job.id}")
        for name, expected in job.static_inputs.items():
            require(receipt["staticInputSha256"][name] == expected,
                    f"static input pin mismatch: {job.id}: {name}")
        expected_source = receipt["inputSha256"].get(job.source or "")
        require(receipt.get("sourceSha256") == expected_source, f"source SHA mismatch: {job.id}")
        require(receipt.get("artifactSha256") ==
                (receipt["outputSha256"].get(job.output or "") if job.is_lean else None),
                f"primary artifact SHA mismatch: {job.id}")

    def _audit_closure(self, job: Any, closure: dict[str, Any], environment: Any) -> None:
        require(closure.get("schema") == CLOSURE_SCHEMA and
                closure.get("targetModule") == job.module and
                closure.get("targetOutput") == str(Path(job.output).resolve()) and
                closure.get("sharedArtifactDigest") == environment.shared_digest and
                closure.get("closureDigest") == digest_value(
                    {key: value for key, value in closure.items() if key != "closureDigest"}),
                f"closure identity/digest mismatch: {job.id}")
        modules = closure.get("modules")
        require(type(modules) is list and modules, f"empty closure: {job.id}")
        require([item.get("module") for item in modules] ==
                sorted(item["module"] for item in modules), f"unsorted closure: {job.id}")
        edges = closure.get("edges")
        require(type(edges) is dict, f"missing closure edges: {job.id}")
        resource_modules: dict[str, Any] = {}
        for record in modules:
            module = record["module"]
            source = Path(record["source"])
            require(source == module_path(environment.proof_root, module, ".lean"),
                    f"noncanonical closure source: {job.id}: {module}")
            inherited = record.get("sourceBinding") == "trusted-root-and-W-source"
            info = audit_source(source, record.get("sourceSha256"), allow_heartbeat=inherited)
            require(edges.get(module) == list(info.imports),
                    f"closure imports differ from actual source: {job.id}: {module}")
            require(record.get("localMaxRecDepth") == local_depths(info),
                    f"closure resource audit mismatch: {job.id}: {module}")
            if info.rec_depths:
                resource_modules[module] = {"source": str(source), "sourceSha256": info.sha256,
                                            "localMaxRecDepth": local_depths(info)}
            if record.get("role") == "target":
                require(module == job.module and not inherited and
                        record.get("output") == str(Path(job.output).resolve()),
                        f"wrong closure target: {job.id}")
            else:
                require(record.get("role") == "dependency" and
                        Path(record.get("artifact", "")) == module_path(environment.artifact_root, module),
                        f"wrong closure dependency artifact: {job.id}: {module}")
                primary = module_path(environment.artifact_root, module)
                actual_binding = binding(module, primary)
                actual_bundle = artifact_bundle(module, primary)
                require(record.get("artifactBinding") == actual_binding and
                        record.get("artifactBindingDigest") == actual_binding["bindingDigest"] and
                        record.get("artifactBundle") == actual_bundle and
                        record.get("artifactSha256") == actual_binding["sha256"],
                        f"dependency artifact/bundle changed: {job.id}: {module}")
        require(closure.get("sourceResourceSettings") == {
            "reason": "fixed checked-in/generated kernel decide/norm_num certificate elaboration",
            "dynamicIncreaseAllowed": False, "cliHeartbeatOrRecDepthOverrideAllowed": False,
            "modules": resource_modules}, f"source resource policy mismatch: {job.id}")
        require(set(closure.get("artifactBindings", {})) ==
                {item["module"] for item in modules if item.get("role") == "dependency"} and
                set(closure.get("artifactBundleBindings", {})) ==
                {item["module"] for item in modules if item.get("role") == "dependency"},
                f"closure artifact indexes are incomplete: {job.id}")

    def _lean_receipt(self, job: Any, receipt: dict[str, Any], environment: Any,
                      closure: dict[str, Any]) -> None:
        source = Path(job.source).resolve()
        final = Path(job.output).resolve()
        info = audit_source(source, receipt["sourceSha256"])
        require(job.action == "render-aggregate" or job.id.startswith("batch:"),
                f"unexpected packed DAG Lean job class: {job.id}")
        if job.action == "render-aggregate":
            require(read_regular(source, "aggregate source") == expected_aggregate_source(job),
                    f"actual generated aggregate source differs from exact rendering: {job.id}")
            self.aggregate_coverage.append((job.action_data["start"], job.action_data["stop"]))
        closure_path = self.config.work_dir / "closures" / f"{closure['closureDigest']}.json"
        persisted, _ = load_json(closure_path, "project closure")
        require(persisted == closure and receipt.get("projectClosureRecord") == str(closure_path) and
                receipt.get("projectClosureDigest") == closure["closureDigest"] and
                receipt.get("sourceResourceSettings") == closure["sourceResourceSettings"] and
                receipt.get("projectModuleCount") == len(closure["modules"]) and
                receipt.get("externalArtifactIdCount") == len(closure["externalArtifactIds"]),
                f"persisted/receipt closure mismatch: {job.id}")
        staged = module_path(environment.workspace / "proof", job.module, ".lean")
        source_sha = digest_bytes(read_regular(source, "authoritative Lean source"))
        staging = receipt.get("leanSourceStaging")
        require(type(staging) is dict and
                staging.get("authoritativeSource") == str(source) and
                staging.get("compiledSource") == str(staged.resolve()) and
                all(staging.get(key) == source_sha for key in
                    ("sourceSha256", "compiledSourceSha256", "postExecutionSourceSha256",
                     "postExecutionCompiledSourceSha256")) and
                digest_bytes(read_regular(staged, "staged Lean source")) == source_sha,
                f"authoritative/staged source bytes differ: {job.id}")
        previous = staging.get("previousCompiledSourceSha256")
        require(previous is None or HEX64_RE.fullmatch(str(previous)) is not None,
                f"invalid previous staged source hash: {job.id}")
        core = receipt.get("core")
        require(type(core) is int and core >= 0, f"Lean job is not pinned to one core: {job.id}")
        temporary_dir = temporary_directory(environment.artifact_root, job)
        temporary = module_path(temporary_dir, job.module)
        command = ["/usr/bin/taskset", "-c", str(core), str(environment.lean_executable), "-T1",
                   "-o", str(temporary), str(staged.resolve())]
        policy = {"mode": "newly-compiled-default-heartbeat",
                  "sourceAndCommandHaveNoHeartbeatOverride": True, "defaultHeartbeat": True,
                  "singleCoreVerified": True, "dashT1Present": True,
                  "tasksetSingleCpuVerified": True, "ownerThreadLimit": "LEAN_NUM_THREADS=1"}
        require(receipt.get("command") == command and receipt.get("resourcePolicy") == policy and
                receipt.get("reserveGiB") == self.config.lean_gib and
                receipt.get("leanPath") == environment.lean_path,
                f"exact Lean command/resource policy mismatch: {job.id}")
        require(not temporary_dir.exists() and not temporary.exists(),
                f"temporary Lean output remains: {job.id}: {temporary_dir}")
        output = receipt.get("leanOutput")
        require(type(output) is dict and output.get("temporaryOutput") == str(temporary) and
                output.get("finalOutput") == str(final), f"Lean output path mismatch: {job.id}")
        final_bundle = artifact_bundle(job.module, final)
        require_complete_bundle(final_bundle, job.module)
        require(output.get("finalArtifactBundle") == final_bundle,
                f"final artifact bundle bytes/stat ledger mismatch: {job.id}")
        final_primary = next(item for item in final_bundle["files"] if Path(item["path"]) == final)
        expected_final_binding = {key: value for key, value in final_primary.items()
                                  if key != "relativePath"}
        require(output.get("finalBinding") == expected_final_binding and
                receipt.get("artifactSha256") == final_primary["sha256"] and
                set(receipt["outputSha256"]) == {item["path"] for item in final_bundle["files"]} and
                all(receipt["outputSha256"][item["path"]] == item["sha256"]
                    for item in final_bundle["files"]),
                f"final output hashes/bindings mismatch: {job.id}")
        temporary_bundle = output.get("temporaryArtifactBundle")
        temporary_binding = output.get("temporaryBinding")
        require(type(temporary_bundle) is dict and type(temporary_binding) is dict and
                temporary_bundle.get("module") == job.module and
                temporary_bundle.get("primary") == str(temporary) and
                temporary_bundle.get("primarySha256") == final_bundle["primarySha256"],
                f"temporary/final primary binding mismatch: {job.id}")
        projection = lambda bundle: [{"relativePath": item.get("relativePath"),
                                     "sha256": item.get("sha256"), "sizeBytes": item.get("sizeBytes")}
                                    for item in bundle.get("files", [])]
        require(projection(temporary_bundle) == projection(final_bundle),
                f"temporary/final complete bundle bytes differ: {job.id}")
        temporary_primary = next((item for item in temporary_bundle["files"]
                                  if Path(item["path"]) == temporary), None)
        require(temporary_primary is not None and temporary_binding ==
                {key: value for key, value in temporary_primary.items() if key != "relativePath"},
                f"temporary primary receipt mismatch: {job.id}")
        reports = audit_axioms(source, Path(receipt["log"]), job.action_data, info)
        require(receipt.get("axiomReports") == reports,
                f"receipt axiom reports differ from independently parsed log: {job.id}")
        # Register only after every final artifact and axiom check succeeds.
        environment.generated_bindings[job.module] = {
            "module": job.module, "artifact": str(final), "artifactSha256": final_primary["sha256"],
            "copyStat": final_primary["statSignature"], "artifactBundle": final_bundle,
            "bindingId": "generated-dag", "receiptFingerprint": receipt["fingerprint"],
            "artifactSourceBinding": "executed-or-cached-valid-receipt",
        }
        if job.id == self.final_id:
            self.final_reports = reports

    def _coverage(self, intervals: Iterable[tuple[int, int]], label: str) -> int:
        ordered = sorted(intervals)
        cursor = self.config.start
        rows = 0
        for left, right in ordered:
            require(type(left) is int and type(right) is int and left == cursor and left < right,
                    f"{label} has a gap/overlap at {cursor}: {left, right}")
            rows += right - left
            cursor = right
        require(cursor == self.config.stop, f"{label} stops at {cursor}, not {self.config.stop}")
        return rows

    def run(self) -> dict[str, Any]:
        config = self.config
        config.root = config.root.resolve()
        config.work_dir = config.work_dir.resolve()
        config.build_root = config.build_root.resolve()
        config.environment_manifest = config.environment_manifest.resolve()
        config.driver = config.driver.resolve()
        require(0 <= config.start < config.stop <= 133640 and config.batch_size > 0 and
                1 <= config.lean_gib <= 24, "invalid requested Batch DAG interval/resources")
        driver, driver_sha = self._load_driver()
        manifest, _ = load_json(config.environment_manifest, "environment manifest")
        workspace = Path(manifest.get("workspace", ""))
        require(workspace.is_absolute(), "environment workspace is not absolute")
        environment = driver.Environment(config.environment_manifest, config.root,
                                         workspace, config.build_root)
        expected_env = expected_environment(environment)
        require(sha256_file(config.driver, "driver") == driver_sha,
                "stale driver hash after environment load")
        dag = driver.build_dag(config.start, config.stop, config.work_dir, config.build_root,
                               environment, config.lean_gib, config.batch_size)
        require(dag.batch_size == config.batch_size and config.batch_size > 0,
                "genuine packed Batch DAG required")
        full = (config.start, config.stop, config.batch_size) == (0, 133640, 100)
        if full:
            require(len(dag.jobs) == 8172 and len(dag.leaf_intervals) == 1337,
                    f"full DAG must contain exactly 8172 jobs/1337 leaves, got {len(dag.jobs)}")
            require(dag.final_id == "aggregate:0:133640" and
                    dag.final_theorem == "ordinaryPiOn_0_133640",
                    "full DAG final aggregate/theorem identity mismatch")
        self.final_id = dag.final_id
        expected_names = {receipt_name(identifier) for identifier in dag.jobs}
        require(len(expected_names) == len(dag.jobs), "receipt filename collision")
        receipts_dir = config.work_dir / "receipts"
        require(receipts_dir.is_dir() and not receipts_dir.is_symlink(), "missing receipts directory")
        actual_entries = list(receipts_dir.iterdir())
        require(all(entry.is_file() and not entry.is_symlink() for entry in actual_entries),
                "non-regular receipt directory entry")
        actual_names = {entry.name for entry in actual_entries}
        missing = sorted(expected_names - actual_names)
        extra = sorted(actual_names - expected_names)
        require(not missing and not extra,
                f"receipt set mismatch: missing={len(missing)} extra={len(extra)}; "
                f"first missing={missing[:1]} first extra={extra[:1]}")
        self._coverage(dag.leaf_intervals, "leaf coverage")
        for job in dag.jobs.values():
            try:
                dependencies = {dep: self.fingerprints[dep] for dep in job.deps}
                require(len(dependencies) == len(job.deps), "unknown/unordered dependency")
                closure = None
                closure_digest = None
                if job.is_lean:
                    closure = environment.closure(job.module, Path(job.source), Path(job.output))
                    self._audit_closure(job, closure, environment)
                    closure_digest = closure["closureDigest"]
                fingerprint = expected_fingerprint(job, environment, driver_sha,
                                                   dependencies, closure_digest)
                path = receipts_dir / receipt_name(job.id)
                receipt, receipt_sha = load_json(path, "DAG receipt")
                self._common_receipt(job, receipt, fingerprint, dependencies,
                                     environment, expected_env, driver_sha)
                if job.action == "prepared-columns":
                    prepared, _ = load_json(Path(job.outputs[0]), "prepared-columns manifest")
                    require(prepared == {"schema": "elkies28-prepared-columns-v1", "count": 94,
                                         "bindingDigest": environment.column_digest,
                                         "producerFinalReportSha256":
                                             environment.column_data.get("finalReportSha256"),
                                         "environmentManifestSha256": environment.manifest_sha256},
                            "prepared-columns manifest mismatch")
                if job.action == "generate-batch":
                    self.batch_coverage.append(check_batch_receipt(job, receipt, environment))
                else:
                    require(receipt.get("batchGeneration") is None,
                            f"unexpected Batch generation evidence: {job.id}")
                if job.is_lean:
                    self._lean_receipt(job, receipt, environment, closure)
                job.project_closure_digest = closure_digest
                job.fingerprint = fingerprint
                self.fingerprints[job.id] = fingerprint
                self.counts[job.kind] += 1
                if job.id.startswith("batch:"):
                    self.classes["batch"] += 1
                elif job.action_data.get("aggregateKind") == "batch-interval":
                    self.classes["batch-interval"] += 1
                elif job.id.startswith("aggregate:"):
                    self.classes["aggregate"] += 1
                elif job.action:
                    self.classes[job.action] += 1
                else:
                    self.classes[job.id.rsplit(":", 1)[-1]] += 1
                if job.id == dag.final_id:
                    self.final_receipt_sha = receipt_sha
                require(sha256_file(config.driver, "driver") == driver_sha,
                        f"stale driver hash while auditing {job.id}")
            except (AuditError, OSError, ValueError, KeyError, TypeError, RuntimeError) as error:
                if isinstance(error, AuditError) and str(error).startswith(job.id):
                    raise
                raise AuditError(f"{job.id}: {error}") from error
        rows = self._coverage(self.batch_coverage, "Batch row coverage")
        require(rows == config.stop - config.start, "Batch row count mismatch")
        for job in dag.jobs.values():
            if job.id.startswith("aggregate:") or job.action_data.get("aggregateKind") == "batch-interval":
                children = job.action_data["children"]
                require(children[0][0] == job.action_data["start"] and
                        children[-1][1] == job.action_data["stop"] and
                        all(left[1] == right[0] for left, right in zip(children, children[1:])),
                        f"aggregate interval children have gap/overlap: {job.id}")
        final = dag.jobs[dag.final_id]
        require(final.action_data["start"] == config.start and
                final.action_data["stop"] == config.stop and
                final.action_data["theorem"] == dag.final_theorem,
                "final interval/theorem does not cover requested range")
        if full:
            expected_target = ("Elkies28.NonScalar.GeneratedAggregates.R000000R133640."
                               "ordinaryPiOn_0_133640")
            require(final.module == "NonScalar.GeneratedAggregates.R000000R133640" and
                    final.action_data["namespace"] == "Elkies28.NonScalar.GeneratedAggregates.R000000R133640" and
                    len(self.final_reports) == 1 and
                    self.final_reports[0]["leanName"] == expected_target,
                    "genuine final OrdinaryPiOn theorem axiom target mismatch")
        temporary_root = environment.artifact_root / ".non-scalar-part"
        if temporary_root.exists():
            require(temporary_root.is_dir() and not temporary_root.is_symlink() and
                    not list(temporary_root.iterdir()), "temporary Lean output tree is not empty")
        require(self.final_receipt_sha and sha256_file(config.driver, "driver") == driver_sha,
                "missing final receipt digest or stale driver at completion")
        graph_digest = digest_value({identifier: {"fingerprint": self.fingerprints[identifier],
                                                   "dependencies": dag.jobs[identifier].deps}
                                     for identifier in dag.jobs})
        return {
            "schema": "elkies28-independent-non-scalar-dag-audit-v1", "accepted": True,
            "auditOnly": True,
            "proofBoundary": "Receipt/source/artifact audit only; no independent Lean re-elaboration or recompilation.",
            "start": config.start, "stop": config.stop, "batchSize": config.batch_size,
            "fullProductionInterval": full, "receipts": sum(self.counts.values()),
            "jobsByKind": dict(sorted(self.counts.items())),
            "jobsByClass": dict(sorted(self.classes.items())),
            "leafCount": len(dag.leaf_intervals), "rowCoverage": rows,
            "batchIntervals": len(self.batch_coverage), "aggregateIntervals": len(self.aggregate_coverage),
            "driverSha256": driver_sha, "environmentManifestSha256": environment.manifest_sha256,
            "graphDigest": graph_digest, "finalJob": dag.final_id, "finalTheorem": dag.final_theorem,
            "finalReceiptFingerprint": self.fingerprints[dag.final_id],
            "finalReceiptSha256": self.final_receipt_sha,
            "finalAxiomReportCount": len(self.final_reports),
            "finalAxiomTarget": self.final_reports[0]["leanName"] if len(self.final_reports) == 1 else None,
        }


def parse_args(argv: list[str] | None = None) -> Config:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--work-dir", type=Path, default=ROOT / ".scratch/non-scalar-full-dag-v1")
    parser.add_argument("--build-root", type=Path,
                        default=ROOT / ".scratch/non-scalar-driver-v3/build")
    parser.add_argument("--environment-manifest", type=Path,
                        default=ROOT / ".scratch/non-scalar-environment/manifest.json")
    parser.add_argument("--driver", type=Path, default=ROOT / "scripts/non-scalar/drive_non_scalar.py",
                        help="current driver used only as an environment/DAG parser")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, default=133640)
    parser.add_argument("--batch-size", type=int, default=100)
    parser.add_argument("--lean-gib", type=int, default=8)
    args = parser.parse_args(argv)
    return Config(args.root, args.work_dir, args.build_root, args.environment_manifest,
                  args.start, args.stop, args.batch_size, args.lean_gib, args.driver)


def main(argv: list[str] | None = None) -> int:
    try:
        summary = Verifier(parse_args(argv)).run()
    except (AuditError, OSError, ValueError, KeyError, TypeError, RuntimeError) as error:
        print(json.dumps({"schema": "elkies28-independent-non-scalar-dag-audit-v1",
                          "accepted": False, "auditOnly": True,
                          "proofBoundary": "Receipt/source/artifact audit only; no Lean invoked.",
                          "error": str(error)}, sort_keys=True), file=sys.stderr)
        return 1
    print(json.dumps(summary, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
