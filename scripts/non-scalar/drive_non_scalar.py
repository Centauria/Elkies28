#!/usr/bin/env python3
"""Resumable, content-bound DAG driver for the bounded non-scalar proof.

Lean jobs use an authenticated environment manifest, never synthesized Lake
``--setup`` JSON.  A companion preparer enumerates and hashes the external
build roots once.  Project imports are resolved recursively from ``ROOT/proof``
to exact source/olean pairs; private editable outputs and explicitly prepared
column artifacts have declared priority over the workspace build root.

Only aligned 100-row (or exact boundary-partial) leaves are generated.  At most
three physically pinned, one-core Lean jobs and 24 GiB of reservations run at
once, retaining seven GiB of a 31-GiB budget.  The verified prepared Common and
93 column-block oleans are inputs, not 94 redundant jobs.  GeneratedColumns.All
is forbidden everywhere.  A dry run performs preparation validation but writes
nothing and does not require not-yet-generated row sources.
"""
from __future__ import annotations

import argparse
from collections import Counter, OrderedDict
from dataclasses import dataclass, field
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import threading
import time
from typing import Any, Callable, Iterable, Protocol

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / "scripts" / "non-scalar"
NON_SCALAR_ROWS = 133640
LEAF_SIZE = 100
COLUMN_COUNT = 93
TOTAL_GIB = 31
HEADROOM_GIB = 7
RESERVATION_GIB = TOTAL_GIB - HEADROOM_GIB
DEFAULT_LEAN_GIB = 8
DEFAULT_TIMEOUT_SECONDS = 900
CACHE_ENTRIES = 65536
MAX_PATH_BYTES = 4096
RECEIPT_SCHEMA = "elkies28-non-scalar-dag-receipt-v3"
ENVIRONMENT_SCHEMA = "elkies28-non-scalar-environment-v1"
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
AXIOM_COMMAND = re.compile(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$")
AXIOM_DEPENDS = re.compile(
    r"(?m)^\s*'?([A-Za-z0-9_.']+?)'?\s+depends on axioms:\s*\[([^]]*)\]")
AXIOM_INDEPENDENT = re.compile(
    r"(?m)^\s*'?([A-Za-z0-9_.']+?)'?\s+does not depend on any axioms\s*$")
FORBIDDEN_IMPORT = "NonScalar.GeneratedColumns.All"
FORBIDDEN_CONSTRUCT = re.compile(
    r"\b(?:axiom|sorry|admit|postulate|native_decide|unsafe|opaque|implemented_by)\b"
    r"|set_option\s+maxHeartbeats")
IMPORT_RE = re.compile(r"(?m)^\s*import\s+(?:all\s+)?([A-Za-z0-9_'.]+)\s*$")
MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
PART_RE = re.compile(r"(?:\.part|\.partial|\.tmp|\.temp)(?:\.|$)", re.IGNORECASE)


class DriverError(RuntimeError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise DriverError(message)


def sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def canonical_hash(value: Any) -> str:
    payload = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(payload).hexdigest()


def atomic_json(path: Path, value: Any) -> None:
    # Do not write a prepared/rendered artifact over a producer process that has
    # visibly started changing it. Publication itself is still atomic os.replace.
    if path.exists():
        signature = stat_signature(path)
        before = sha256(path)
        require(stat_signature(path) == signature and sha256(path) == before,
                f"output being concurrently modified: {path}")
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_bytes((json.dumps(value, indent=2, sort_keys=True) + "\n").encode())
    os.chmod(temporary, 0o600)
    os.replace(temporary, path)


def display(path: Path) -> str:
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def absolute(path: Path, label: str) -> Path:
    require(path.is_absolute(), f"{label} must be absolute: {path}")
    return path.resolve(strict=True)


def within(path: Path, root: Path) -> bool:
    try:
        path.relative_to(root)
        return True
    except ValueError:
        return False


def module_path(root: Path, module: str, suffix: str = ".olean") -> Path:
    require(MODULE_RE.fullmatch(module) is not None, f"invalid Lean module: {module!r}")
    return root / (module.replace(".", "/") + suffix)


def binding_fingerprint(module: str, path: Path, expected_sha: str | None = None) -> dict[str, Any]:
    before = stat_signature(path)
    actual_sha = CONTENT.verify(path, expected_sha) if expected_sha else CONTENT.digest(path)
    after = stat_signature(path)
    require(before == after, f"artifact stat changed while reading: {path}")
    result = {"namespace": module, "path": str(path), "stat": list(after),
              "statSignature": list(after), "size": after[4], "sizeBytes": after[4],
              "sha256": actual_sha}
    result["bindingDigest"] = canonical_hash(result)
    return result


def stat_signature(path: Path) -> tuple[int, ...]:
    stat = path.stat()
    require(stat.st_mode & 0o170000 == 0o100000 and not path.is_symlink(),
            f"not a non-symlink regular file: {path}")
    return (stat.st_dev, stat.st_ino, stat.st_mode, stat.st_nlink, stat.st_size,
            stat.st_mtime_ns, stat.st_ctime_ns)


class ContentCache:
    """Stat-gated byte hashing; ctime/inode changes defeat restored mtimes."""

    def __init__(self, capacity: int = CACHE_ENTRIES):
        require(capacity > 0, "cache capacity must be positive")
        self.capacity = capacity
        self.entries: OrderedDict[str, tuple[tuple[int, ...], str]] = OrderedDict()
        self.lock = threading.Lock()

    def prime(self, path: Path, signature: Iterable[int], digest: str) -> None:
        require(HEX64_RE.fullmatch(digest) is not None, "invalid cached digest")
        self.entries[str(path)] = (tuple(signature), digest)

    def digest(self, path: Path) -> str:
        require(len(os.fsencode(path)) <= MAX_PATH_BYTES, f"path too long: {path}")
        require(path.is_absolute(), f"content path is not absolute: {path}")
        signature = stat_signature(path)
        key = str(path)
        with self.lock:
            old = self.entries.get(key)
            if old is not None and old[0] == signature:
                self.entries.move_to_end(key)
                return old[1]
        digest = sha256(path)
        require(stat_signature(path) == signature, f"file changed while hashing: {path}")
        with self.lock:
            self.entries[key] = (signature, digest)
            self.entries.move_to_end(key)
            while len(self.entries) > self.capacity:
                self.entries.popitem(last=False)
        return digest

    def verify(self, path: Path, expected: str) -> str:
        actual = self.digest(path)
        require(actual == expected, f"content hash mismatch: {path}: {actual} != {expected}")
        return actual


DRIVER_SHA256 = sha256(Path(__file__).resolve())
CONTENT = ContentCache()


@dataclass
class SourceRecord:
    sha256: str
    imports: tuple[str, ...]


class SourceCache:
    def __init__(self, capacity: int = 8192):
        self.capacity = capacity
        self.entries: OrderedDict[str, tuple[tuple[int, ...], SourceRecord]] = OrderedDict()
        self.lock = threading.Lock()

    def read(self, path: Path) -> SourceRecord:
        signature = stat_signature(path)
        key = str(path)
        with self.lock:
            old = self.entries.get(key)
            if old and old[0] == signature:
                self.entries.move_to_end(key)
                return old[1]
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        text = data.decode("utf-8")
        imports = tuple(IMPORT_RE.findall(text))
        require(FORBIDDEN_IMPORT not in imports and FORBIDDEN_IMPORT not in text,
                f"GeneratedColumns.All forbidden in {path}")
        require(FORBIDDEN_CONSTRUCT.search(text) is None,
                f"forbidden proof construct/heartbeat override in {path}")
        require(stat_signature(path) == signature, f"source changed while reading: {path}")
        record = SourceRecord(digest, imports)
        with self.lock:
            self.entries[key] = (signature, record)
            self.entries.move_to_end(key)
            while len(self.entries) > self.capacity:
                self.entries.popitem(last=False)
        return record


SOURCES = SourceCache()


def load_json(path: Path) -> dict[str, Any]:
    value = json.loads(path.read_text())
    require(type(value) is dict, f"JSON object required: {path}")
    return value


def source_manifest(source_root: Path) -> dict[str, Any]:
    require(source_root.is_dir(), f"missing source directory: {source_root}")
    files = sorted(path for path in source_root.rglob("*.lean")
                   if path.is_file() and not path.is_symlink())
    entries = [{"path": str(path.relative_to(source_root)), "sha256": sha256(path)}
               for path in files]
    return {"schema": "elkies28-source-manifest-v1", "root": str(source_root),
            "files": entries, "digest": canonical_hash(entries)}


def compare_workspace_sources(root: Path, workspace: Path) -> dict[str, Any]:
    left, right = source_manifest(root / "proof"), source_manifest(workspace / "proof")
    require(left["files"] == right["files"] and left["digest"] == right["digest"],
            "root/proof and declared workspace proof are not byte-identical")
    pins = {"lakefile.toml": sha256(root / "lakefile.toml")}
    require(pins["lakefile.toml"] == sha256(workspace / "lakefile.toml"),
            "root/workspace lakefile differs")
    if (root / "lake-manifest.json").is_file():
        pins["lake-manifest.json"] = sha256(root / "lake-manifest.json")
        require(pins["lake-manifest.json"] == sha256(workspace / "lake-manifest.json"),
                "root/workspace lake-manifest differs")
    return {"schema": "elkies28-source-mirror-verification-v1",
            "rootSourceManifest": left, "workspaceSourceManifest": right,
            "commonSourceDigest": left["digest"], "lakePinsSha256": pins}


def matching_record(records: list[dict[str, Any]], field: str, value: str) -> dict[str, Any]:
    matches = [record for record in records if record.get(field) == value]
    require(len(matches) == 1, f"expected one {field}={value}, found {len(matches)}")
    return matches[0]


class Environment:
    """Authenticated Lake capture plus shared and project artifact resolvers."""

    def __init__(self, manifest_path: Path, repository_root: Path,
                 workspace: Path, private_build_root: Path, validate: bool = True):
        self.path = absolute(manifest_path, "environment manifest")
        self.manifest_sha256 = sha256(self.path)
        self.data = load_json(self.path)
        require(self.data.get("schema") == ENVIRONMENT_SCHEMA,
                "wrong environment manifest schema")
        self.root = absolute(repository_root, "project root")
        self.workspace = absolute(workspace, "workspace")
        self.build_root = private_build_root.resolve()
        require(self.root == Path(self.data.get("repositoryRoot", "")).resolve(),
                f"wrong project root for manifest: {self.root}")
        require(self.workspace == Path(self.data.get("workspace", "")).resolve(),
                f"wrong Lake workspace for manifest: {self.workspace}")
        allowed_builds = {Path(item).resolve() for item in self.data.get("permittedPrivateBuildRoots", [])}
        require(self.build_root in allowed_builds,
                f"private build root is not explicitly permitted: {self.build_root}")
        self.proof_root = self.root / "proof"
        require(self.proof_root.is_dir(), f"missing trusted project source root: {self.proof_root}")
        self.project_roots: list[dict[str, Any]] = []
        for record in self.data.get("projectArtifactRoots", []):
            path = Path(record["path"]).resolve()
            require(all(key in record for key in ("id", "path", "priority")),
                    "malformed project artifact root")
            require(type(record["priority"]) is int, "project root priority must be integer")
            if record["id"] == "driver-output":
                require(path == self.build_root / "lib" / "lean",
                        "driver-output root does not equal selected private build root/lib/lean")
            self.project_roots.append({**record, "path": path})
        require(len({r["id"] for r in self.project_roots}) == len(self.project_roots),
                "duplicate project artifact root id")
        self.project_roots.sort(key=lambda r: (r["priority"], r["id"]))
        require(any(r["id"] == "driver-output" for r in self.project_roots),
                "missing explicit driver-output project root")
        require(any(r["id"] == "workspace" for r in self.project_roots),
                "missing explicit workspace project root")
        capture = self.data.get("capturedLakeEnvironment", {})
        self.captured_path_file = Path(capture.get("leanPathFile", "")).resolve()
        self.captured_version_file = Path(capture.get("leanVersionFile", "")).resolve()
        captured_roots = capture.get("leanPath", [])
        require(type(captured_roots) is list and captured_roots and
                all(type(item) is str and Path(item).is_absolute() for item in captured_roots),
                "captured LEAN_PATH must be a nonempty list of absolute paths")
        self.captured_lean_path = os.pathsep.join(captured_roots)
        require(sha256(self.captured_path_file) == capture.get("leanPathFileSha256"),
                "stale captured lean-path.txt")
        require(self.captured_path_file.read_text().strip() == self.captured_lean_path,
                "manifest LEAN_PATH differs from captured Lake output")
        require(sha256(self.captured_version_file) == capture.get("leanVersionFileSha256"),
                "stale captured Lean version")
        version = self.captured_version_file.read_text().strip()
        require(version == capture.get("leanVersion"), "Lean version text mismatch")
        toolchain = self.data.get("toolchain", {})
        require(toolchain.get("version") == version and
                toolchain.get("commit") in version,
                "wrong Lean toolchain version/commit")
        require(Path(capture["leanPath"][-1]).resolve() ==
                Path(toolchain.get("root", "")).resolve(),
                "last captured root is not the pinned Lean toolchain")
        lake = self.data.get("workspacePins", {})
        for key, filename in (("lakefile", "lakefile.toml"), ("manifest", "lake-manifest.json")):
            record = lake.get(key, {})
            path = self.workspace / filename
            require(Path(record.get("path", "")).resolve() == path.resolve(),
                    f"wrong pinned {filename}")
            require(path.is_file() and sha256(path) == record.get("sha256"),
                    f"stale pinned {filename}")
        self.external_roots = {r["id"]: Path(r["path"]).resolve()
                               for r in self.data.get("externalRoots", [])}
        require(len(self.external_roots) == len(self.data.get("externalRoots", [])),
                "duplicate external root id")
        require(self.external_roots, "no declared external roots")
        for root_id, root in self.external_roots.items():
            require(root.is_dir(), f"external root is missing: {root_id}: {root}")
            require(str(root) in captured_roots,
                    f"external root absent from captured LEAN_PATH: {root}")
        self.generic_artifacts = self.data.get("genericArtifacts", [])
        require(type(self.generic_artifacts) is list, "genericArtifacts must be a list")
        self.generic_by_module: dict[str, dict[str, Any]] = {}
        self.generic_by_path: dict[str, dict[str, Any]] = {}
        expected_shared: list[dict[str, str]] = []
        for record in self.generic_artifacts:
            require(all(key in record for key in
                        ("id", "rootId", "path", "sha256", "stat")),
                    "malformed generic artifact ledger entry")
            path = Path(record["path"])
            require(path.is_absolute() and not PART_RE.search(path.name),
                    f"orphan/partial generic artifact: {path}")
            require(record["rootId"] in self.external_roots,
                    f"unknown artifact root: {record['rootId']}")
            root = self.external_roots[record["rootId"]]
            require(within(path.resolve(), root), f"artifact escapes declared root: {path}")
            key = str(path)
            require(key not in self.generic_by_path, f"duplicate generic path: {path}")
            self.generic_by_path[key] = record
            expected_shared.append({"path": key, "sha256": record["sha256"]})
            if path.suffix == ".olean":
                relative = path.relative_to(root).with_suffix("")
                module = ".".join(relative.parts)
                require(MODULE_RE.fullmatch(module) is not None,
                        f"invalid external artifact module: {module}")
                require(module not in self.generic_by_module,
                        f"ambiguous external module collision: {module}")
                CONTENT.prime(path, record["stat"], record["sha256"])
                self.generic_by_module[module] = record
        expected_shared.sort(key=lambda item: item["path"])
        self.shared_digest = canonical_hash(expected_shared)
        require(self.shared_digest == self.data.get("sharedArtifactDigest"),
                "shared artifact digest mismatch")
        self.column_data = self.data.get("preparedColumns", {})
        require(self.column_data.get("policy") == "prepared-common-plus-93-blocks",
                "prepared Common+93 column policy required")
        self.column_bindings: dict[str, dict[str, Any]] = {}
        for record in self.column_data.get("modules", []):
            module = record["module"]
            require(module != FORBIDDEN_IMPORT and module not in self.column_bindings,
                    f"duplicate/forbidden column binding: {module}")
            self.column_bindings[module] = record
        require(len(self.column_bindings) == COLUMN_COUNT + 1,
                f"expected Common plus 93 prepared blocks, got {len(self.column_bindings)}")
        self.column_digest = canonical_hash(self.column_data["modules"])
        require(self.column_digest == self.column_data.get("bindingDigest"),
                "prepared column binding digest mismatch")
        mirrors = self.data.get("projectSourceMirrors", [])
        self.mirrors: dict[str, dict[str, Any]] = {}
        for mirror in mirrors:
            module = mirror["module"]
            require(module not in self.mirrors, f"duplicate source mirror: {module}")
            self.mirrors[module] = mirror
        private_names = [str(r["path"]) for r in self.project_roots]
        # Prepared roots precede the captured workspace; captured values otherwise
        # remain byte-for-byte in their genuine Lake order.
        self.lean_path = os.pathsep.join(dict.fromkeys(private_names + captured_roots))
        self.preparation = self.data.get("prepare_environment", {})
        if self.preparation:
            require(self.preparation.get("artifactPolicy") ==
                    "declared-workspace-and-prepared-private-bindings-only",
                    "unknown workspace artifact policy")
            binding_path = Path(self.preparation["genericSourceBindings"])
            require(absolute(binding_path, "generic source bindings").is_file() and
                    sha256(binding_path) == self.preparation["genericSourceBindingsSha256"],
                    "stale genuine source binding record")
            query = load_json(binding_path)
            require(query.get("schema") == "root-genuine-generic-source-bindings-v1" and
                    query.get("genuineQueryExitStatus") == 0 and
                    query.get("projectSourceMirrors") == self.data.get("projectSourceMirrors") and
                    len(self.mirrors) == query.get("moduleCount"),
                    "workspace mirror set differs from genuine query bindings")
            expected_query = ["lake", "--json", "--no-ansi", "query"] + [
                f"@/+{module}:olean" for module in ("NonScalar.DivisibleShardSupport",
                                                 "NonScalar.Large48463RootCert",
                                                 "NonScalar.OrdinaryPiOn", "NonScalar.ShardRowSupport")]
            require(query.get("genuineLakeQueryCommand") == expected_query and
                    FORBIDDEN_IMPORT not in " ".join(expected_query),
                    "unbounded/unauthenticated Lake query provenance")
            log = Path(query["genuineLakeQueryLog"])
            require(log.is_file() and sha256(log) == query["genuineLakeQueryLogSha256"],
                    "stale genuine Lake query log")
            # Both ROOT and actual compiled W sources must currently have the
            # recorded bytes. Never select a W olean from a different source.
            for mirror in self.mirrors.values():
                require(Path(mirror["rootSource"]) == module_path(self.proof_root,
                                                                   mirror["module"], ".lean"),
                        "binding root source is not trusted")
                left = sha256(Path(mirror["rootSource"]))
                right = sha256(Path(mirror["source"]))
                require(left == right == mirror["rootSourceSha256"] == mirror["sha256"],
                        f"stale root/workspace source bytes: {mirror['module']}")
                artifact = Path(mirror["artifact"])
                require(within(artifact.resolve(),
                               next(r["path"] for r in self.project_roots
                                    if r["id"] == "workspace")) and artifact.is_file(),
                        f"workspace artifact escapes binding root: {artifact}")
            require(self.preparation.get("externalRootChanges") == [],
                    "undocumented root changes during preparation")
        self.environment_provenance = {
            "schema": ENVIRONMENT_SCHEMA,
            "manifest": str(self.path), "manifestSha256": self.manifest_sha256,
            "capturedLeanPathFile": str(self.captured_path_file),
            "capturedLeanPathFileSha256": capture["leanPathFileSha256"],
            "capturedLeanPath": self.captured_lean_path,
            "effectiveLeanPath": self.lean_path,
            "leanVersion": version, "sharedArtifactDigest": self.shared_digest,
            "workspace": str(self.workspace),
        }
        if validate:
            self.validate_shared()
            self.validate_columns()

    def validate_shared(self) -> None:
        """Enumerate again and hash changed entries, without per-row copies."""
        actual: set[str] = set()
        for root_id, root in self.external_roots.items():
            for path in root.rglob("*"):
                if path.is_symlink():
                    require(not path.is_file(), f"symlink artifact is not pinned: {path}")
                    continue
                if not path.is_file():
                    continue
                require(not PART_RE.search(path.name), f"orphan partial artifact: {path}")
                key = str(path)
                record = self.generic_by_path.get(key)
                require(record is not None and record["rootId"] == root_id,
                        f"unledgered external artifact: {path}")
                CONTENT.verify(path, record["sha256"])
                actual.add(key)
        missing = set(self.generic_by_path) - actual
        require(not missing, f"missing generic artifacts: {sorted(missing)[:3]}")

    def validate_external_ids(self, artifact_ids: Iterable[str]) -> None:
        by_id = {record["id"]: record for record in self.generic_artifacts}
        for artifact_id in artifact_ids:
            record = by_id.get(artifact_id)
            require(record is not None, f"unknown generic artifact id: {artifact_id}")
            CONTENT.verify(Path(record["path"]), record["sha256"])

    def validate_columns(self) -> None:
        for path_key, sha_key in (("plan", "planSha256"),
                                  ("finalReport", "finalReportSha256"),
                                  ("sharedReceipts", "sharedReceiptsSha256"),
                                  ("blockReceipts", "blockReceiptsSha256")):
            path = Path(self.column_data[path_key])
            require(path.is_file() and sha256(path) == self.column_data[sha_key],
                    f"stale prepared-column {path_key}")
        axiom = self.column_data.get("axiomEvidence", {})
        if axiom:
            require(axiom.get("representativeReportCount") == 13,
                    "missing validated producer axiom evidence")
            for path_key, sha_key in (("receipt", "receiptSha256"),
                                      ("source", "sourceSha256"), ("log", "logSha256")):
                path = Path(axiom[path_key])
                require(path.is_file() and sha256(path) == axiom[sha_key],
                        f"stale producer axiom {path_key}")
            require(audit_axiom_log(Path(axiom["source"]), Path(axiom["log"])) ==
                    axiom.get("reports"), "producer axiom reports differ from pinned evidence")
        for module, record in self.column_bindings.items():
            source = Path(record["source"])
            artifact = Path(record["artifact"])
            require(within(source.resolve(), self.proof_root),
                    f"column source outside trusted root: {source}")
            project_roots = [r["path"] for r in self.project_roots
                             if r["id"] == "prepared-columns"]
            require(any(within(artifact.resolve(), path) for path in project_roots),
                    f"column artifact outside declared private binding root: {artifact}")
            CONTENT.verify(source, record["sourceSha256"])
            CONTENT.verify(artifact, record["artifactSha256"])
            receipt = Path(record["producerReceipt"])
            require(receipt.is_file() and sha256(receipt) == record["producerReceiptSha256"],
                    f"stale column producer receipt for {module}")

    def source_for(self, module: str, explicit: Path | None = None) -> tuple[Path, SourceRecord, str]:
        project = module_path(self.proof_root, module, ".lean")
        if explicit is not None:
            require(explicit.resolve() == project.resolve(),
                    f"source {explicit} does not match trusted module path {project}")
        if project.is_file():
            return project, SOURCES.read(project), "trusted-root"
        # A mirror is usable only by exact module/path/hash declaration; there is
        # deliberately no filesystem search fallback.
        if module in self.mirrors:
            mirror = self.mirrors[module]
            source = Path(mirror["source"])
            Wproof = self.workspace / "proof"
            require(within(source.resolve(), Wproof.resolve()),
                    f"undeclared mirror source root: {source}")
            record = SOURCES.read(source)
            require(record.sha256 == mirror["sha256"], f"stale source mirror: {module}")
            return source, record, mirror.get("id", "declared-workspace-mirror")
        orphan = [str(module_path(r["path"], module)) for r in self.project_roots
                  if module_path(r["path"], module).is_file()]
        require(not orphan, f"orphan project artifact without trusted source: {orphan}")
        raise DriverError(f"missing trusted project source for {module}")

    def project_artifact(self, module: str) -> tuple[Path, dict[str, Any]]:
        if module in self.column_bindings:
            record = self.column_bindings[module]
            path = Path(record["artifact"])
            require(path.is_file(), f"prepared artifact missing: {path}")
            CONTENT.verify(path, record["artifactSha256"])
            return path, record
        candidates = []
        for root in self.project_roots:
            path = module_path(root["path"], module)
            if path.exists():
                require(path.is_file() and not path.is_symlink(),
                        f"non-regular project artifact: {path}")
                candidates.append((root, path))
        if not candidates:
            raise DriverError(f"missing project olean for {module}")
        best = candidates[0][0]["priority"]
        selected = [item for item in candidates if item[0]["priority"] == best]
        require(len(selected) == 1, f"ambiguous project artifacts at equal trust rank: {module}")
        root, path = selected[0]
        if root["id"] == "workspace":
            mirror = self.mirrors.get(module)
            require(mirror is not None,
                    f"unbound workspace source/artifact pair: {module}")
            mirror_source = Path(mirror["source"])
            require(within(mirror_source.resolve(), (self.workspace / "proof").resolve()) and
                    SOURCES.read(mirror_source).sha256 == mirror["sha256"],
                    f"wrong workspace producer source: {module}")
            trusted_source = module_path(self.proof_root, module, ".lean")
            require(trusted_source.is_file() and
                    SOURCES.read(trusted_source).sha256 == mirror["sha256"],
                    f"root source differs from workspace producer source: {module}")
            expected_artifact_sha = mirror.get("artifactSha256")
            require(expected_artifact_sha and Path(mirror["artifact"]) == path and
                    CONTENT.verify(path, expected_artifact_sha) == expected_artifact_sha,
                    f"workspace artifact differs from genuine query binding: {module}")
        return path, {"module": module, "artifact": str(path),
                      "artifactSha256": CONTENT.digest(path),
                      "bindingId": root["id"], "artifactSourceBinding": "trusted-source-current"}

    def closure(self, module: str, source: Path, output: Path) -> dict[str, Any]:
        """Resolve the complete project import graph, not just direct imports."""
        expected_output = self.build_root / "lib" / "lean" / (module.replace(".", "/") + ".olean")
        require(output.resolve() == expected_output.resolve(),
                f"output escapes private build root: {output}")
        records: dict[str, dict[str, Any]] = {}
        edges: dict[str, list[str]] = {}
        external: set[str] = set()
        active: set[str] = set()

        def visit(name: str, explicit: Path | None = None, target: bool = False) -> None:
            require(name not in active, f"project import cycle at {name}")
            if name in records:
                return
            active.add(name)
            source_path, source_record, source_binding = self.source_for(name, explicit)
            imports = list(source_record.imports)
            require(name != FORBIDDEN_IMPORT and FORBIDDEN_IMPORT not in imports,
                    f"forbidden All import in {name}")
            edges[name] = imports
            record: dict[str, Any] = {
                "module": name, "source": str(source_path),
                "sourceSha256": source_record.sha256,
                "sourceBinding": source_binding,
            }
            if target:
                record.update({"role": "target", "output": str(output.resolve())})
                CONTENT.verify(source_path, source_record.sha256)
            else:
                artifact, binding = self.project_artifact(name)
                artifact_identity = binding_fingerprint(name, artifact, binding["artifactSha256"])
                record.update({"role": "dependency", **binding,
                               "artifact": str(artifact),
                               "artifactSha256": artifact_identity["sha256"],
                               "artifactBinding": artifact_identity,
                               "artifactBindingDigest": artifact_identity["bindingDigest"]})
                if name in self.column_bindings:
                    require(record["sourceSha256"] ==
                            self.column_bindings[name]["sourceSha256"],
                            f"prepared column source mismatch: {name}")
            records[name] = record
            for imported in imports:
                if (self.proof_root / (imported.replace(".", "/") + ".lean")).is_file() or \
                        imported in self.column_bindings or imported in self.mirrors:
                    visit(imported)
                else:
                    generic = self.generic_by_module.get(imported)
                    if generic is None:
                        # Produce the stronger orphan-source diagnostic where possible.
                        self.source_for(imported)
                    require(generic is not None, f"unresolved Lean import {imported} from {name}")
                    external.add(generic["id"])
            active.remove(name)

        visit(module, source, True)
        # Closure-time checks target the generic artifacts that this job actually
        # imports. Full-root validation already happened at Environment creation;
        # content cache uses ctime/inode/mode/size/mtime, not source mtime alone.
        self.validate_external_ids(sorted(external))
        result = {
            "schema": "elkies28-project-import-closure-v1",
            "targetModule": module, "targetOutput": str(output.resolve()),
            "modules": [records[name] for name in sorted(records)],
            "artifactBindings": {name: records[name]["artifactBinding"]
                                  for name in sorted(records) if "artifactBinding" in records[name]},
            "edges": {name: edges[name] for name in sorted(edges)},
            "externalArtifactIds": sorted(external),
            "sharedArtifactDigest": self.shared_digest,
        }
        result["closureDigest"] = canonical_hash(result)
        return result

    def persist_closure(self, work_dir: Path, closure: dict[str, Any]) -> Path:
        path = work_dir / "closures" / f"{closure['closureDigest']}.json"
        if not path.is_file() or load_json(path) != closure:
            atomic_json(path, closure)
        return path


def load_environment(manifest: Path, root: Path, workspace: Path,
                     build_root: Path) -> Environment:
    return Environment(manifest, root, workspace, build_root)


def shard_name(start: int, stop: int) -> str:
    return f"R{start:06d}R{stop:06d}"


def interval_names(start: int, stop: int) -> tuple[str, str]:
    name = shard_name(start, stop)
    return name, f"ordinaryPiOn_{start}_{stop}"


def leaf_ranges(start: int, stop: int) -> list[tuple[int, int]]:
    require(0 <= start < stop <= NON_SCALAR_ROWS,
            "require 0 <= start < stop <= 133640")
    result = []
    cursor = start
    while cursor < stop:
        boundary = min((cursor // LEAF_SIZE + 1) * LEAF_SIZE, stop)
        result.append((cursor, boundary))
        cursor = boundary
    return result


def adjacent_groups(children: list[tuple[int, int, str]], start: int, stop: int,
                    span: int) -> list[list[tuple[int, int, str]]]:
    result: list[list[tuple[int, int, str]]] = []
    cursor = 0
    while cursor < len(children):
        child_start = children[cursor][0]
        boundary = min((child_start // span + 1) * span, stop)
        group = []
        while cursor < len(children) and children[cursor][0] < boundary:
            group.append(children[cursor])
            cursor += 1
        if group:
            if result:
                require(result[-1][-1][1] == group[0][0], "gap between groups")
            result.append(group)
    require(result and result[0][0][0] == start and result[-1][-1][1] == stop,
            "group coverage does not equal requested interval")
    return result


def balanced_terms(children: list[tuple[int, int, str]]) -> tuple[list[str], str]:
    require(children, "cannot balance an empty aggregate")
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
            require(left[1] == right[0], "non-adjacent concat inputs")
            name = f"h{left[0]}_{right[1]}_{serial}"
            serial += 1
            lines += [f"  have {name} : OrdinaryPiOn {left[0]} {right[1]} :=",
                      f"    ordinaryPiOn_concat {left[2]} {right[2]}"]
            following.append((left[0], right[1], name))
        level = following
    return lines, level[0][2]


@dataclass
class Job:
    id: str
    kind: str
    deps: list[str]
    reserve_gib: int
    command: list[str] = field(default_factory=list)
    static_inputs: dict[str, str] = field(default_factory=dict)
    runtime_inputs: list[str] = field(default_factory=list)
    outputs: list[str] = field(default_factory=list)
    module: str | None = None
    source: str | None = None
    output: str | None = None
    action: str | None = None
    action_data: dict[str, Any] = field(default_factory=dict)
    fingerprint: str = ""
    dependency_fingerprints: dict[str, str] = field(default_factory=dict)
    project_closure_digest: str | None = None

    @property
    def is_lean(self) -> bool:
        return self.kind == "lean"


@dataclass
class Dag:
    jobs: dict[str, Job]
    final_id: str
    final_theorem: str
    leaf_intervals: list[tuple[int, int]]
    column_hashes: dict[str, str]
    dag_hash: str
    environment: Environment


def lean_job(identifier: str, module: str, source: Path, deps: list[str],
             build_root: Path, reserve_gib: int,
             static_inputs: dict[str, str] | None = None,
             action: str | None = None, action_data: dict[str, Any] | None = None) -> Job:
    output = module_path(build_root / "lib" / "lean", module)
    inputs = dict(static_inputs or {})
    if static_inputs is not None and source.is_file():
        inputs[str(source)] = CONTENT.digest(source)
    return Job(id=identifier, kind="lean", deps=deps, reserve_gib=reserve_gib,
               static_inputs=inputs, runtime_inputs=[str(source)], outputs=[str(output)],
               module=module, source=str(source), output=str(output),
               action=action, action_data=action_data or {})


def external_job(identifier: str, kind: str, command: list[str], deps: list[str],
                 inputs: dict[str, str], outputs: list[Path], reserve_gib: int = 1) -> Job:
    return Job(identifier, kind, deps, reserve_gib, command=command,
               static_inputs=inputs, outputs=[str(path) for path in outputs])


def add_job(jobs: dict[str, Job], dependency_fingerprints: dict[str, str], job: Job,
            environment: Environment) -> str:
    require(job.id not in jobs, f"duplicate job id {job.id}")
    require(0 <= job.reserve_gib <= RESERVATION_GIB,
            f"job {job.id} exceeds reservation")
    require(all(dep in dependency_fingerprints for dep in job.deps),
            f"job {job.id} has unknown/unordered dependency")
    job.dependency_fingerprints = {dep: dependency_fingerprints[dep] for dep in job.deps}
    compute_fingerprint(job, environment)
    jobs[job.id] = job
    dependency_fingerprints[job.id] = job.fingerprint
    return job.id


def compute_fingerprint(job: Job, environment: Environment) -> str:
    job.fingerprint = canonical_hash({
        "schema": RECEIPT_SCHEMA, "driverSha256": DRIVER_SHA256,
        "id": job.id, "kind": job.kind, "module": job.module,
        "source": job.source, "output": job.output, "command": job.command,
        "staticInputs": job.static_inputs, "outputs": job.outputs,
        "action": job.action, "actionData": job.action_data,
        "dependencies": job.dependency_fingerprints,
        "environmentManifestSha256": environment.manifest_sha256,
        "sharedArtifactDigest": environment.shared_digest,
        "projectClosureDigest": job.project_closure_digest,
    })
    return job.fingerprint


def build_dag(start: int, stop: int, work_dir: Path, build_root: Path,
              environment: Environment, lean_gib: int) -> Dag:
    require(0 <= start < stop <= NON_SCALAR_ROWS, "invalid requested interval")
    require(1 <= lean_gib <= RESERVATION_GIB, "invalid Lean reservation")
    jobs: dict[str, Job] = {}
    fingerprints: dict[str, str] = {}
    columns_output = work_dir / "manifests" / "prepared-columns.json"
    columns = Job("columns:prepared", "internal", [], 1,
                  outputs=[str(columns_output)], action="prepared-columns",
                  action_data={"count": COLUMN_COUNT + 1,
                               "bindingDigest": environment.column_digest})
    add_job(jobs, fingerprints, columns, environment)
    column_hashes = {module: record["artifactSha256"]
                     for module, record in environment.column_bindings.items()}
    python = sys.executable
    planner = SCRIPTS / "shard_plan.py"
    generator = SCRIPTS / "generate_shard_rows.py"
    checker = SCRIPTS / "check_shard_rows.py"
    tool_hashes = {str(path): CONTENT.digest(path)
                   for path in (planner, generator, checker)}
    pinned_inputs = [ROOT / ".scratch/non-scalar-pilot/input" / name for name in
                     ("Columns.txt", "RelationInput.txt", "RelationInteger.csr")]
    tool_hashes.update({str(path): CONTENT.digest(path) for path in pinned_inputs})
    leaves = leaf_ranges(start, stop)
    leaf_finals: list[tuple[int, int, str]] = []
    for leaf_start, leaf_stop in leaves:
        shard = shard_name(leaf_start, leaf_stop)
        private = work_dir / "shards" / f"{leaf_start:06d}-{leaf_stop:06d}"
        plan_path = private / "source-plan.json"
        out_dir = ROOT / "proof/NonScalar/GeneratedShards" / shard
        prefix = f"leaf:{leaf_start}:{leaf_stop}"
        plan = external_job(prefix + ":plan", "python", [
            python, str(planner), "--start", str(leaf_start), "--stop", str(leaf_stop),
            "--output", str(plan_path)], [], dict(tool_hashes), [plan_path])
        add_job(jobs, fingerprints, plan, environment)
        generated_sources = [out_dir / f"Row{row:05d}.lean"
                             for row in range(leaf_start, leaf_stop)] + [out_dir / "Interval.lean"]
        generate = external_job(prefix + ":generate", "python", [
            python, str(generator), "--start", str(leaf_start), "--stop", str(leaf_stop),
            "--plan", str(plan_path), "--out", str(out_dir)], [plan.id],
            {str(generator): tool_hashes[str(generator)]}, generated_sources)
        generate.runtime_inputs = [str(plan_path)]
        add_job(jobs, fingerprints, generate, environment)
        audit = external_job(prefix + ":audit", "python", [
            python, str(checker), "--plan", str(plan_path), "--shard", str(out_dir),
            "--generator", str(generator)], [generate.id],
            {str(checker): tool_hashes[str(checker)]}, [])
        audit.runtime_inputs = [str(plan_path), *(str(path) for path in generated_sources)]
        add_job(jobs, fingerprints, audit, environment)
        row_ids = []
        for row in range(leaf_start, leaf_stop):
            module = f"NonScalar.GeneratedShards.{shard}.Row{row:05d}"
            source = out_dir / f"Row{row:05d}.lean"
            row_job = lean_job(f"row:{row}", module, source, [audit.id, columns.id],
                               build_root, lean_gib)
            add_job(jobs, fingerprints, row_job, environment)
            row_ids.append(row_job.id)
        interval = lean_job(prefix + ":interval",
                            f"NonScalar.GeneratedShards.{shard}.Interval",
                            out_dir / "Interval.lean", row_ids, build_root, lean_gib)
        add_job(jobs, fingerprints, interval, environment)
        qualified = f"Elkies28.NonScalar.GeneratedShards.{shard}.ordinaryPiOn_{leaf_start}_{leaf_stop}"
        leaf_finals.append((leaf_start, leaf_stop, qualified))
        interval.action_data["interval"] = [leaf_start, leaf_stop]
        compute_fingerprint(interval, environment)
        fingerprints[interval.id] = interval.fingerprint
    children = leaf_finals
    child_ids = {f"{a}:{b}": f"leaf:{a}:{b}:interval" for a, b, _ in leaf_finals}
    aggregate_dir = ROOT / "proof/NonScalar/GeneratedAggregates"
    for span in (1000, 10000):
        if len(children) <= 1:
            break
        next_children = []
        next_ids = {}
        for group in adjacent_groups(children, start, stop, span):
            if len(group) == 1:
                child = group[0]
                next_children.append(child)
                next_ids[f"{child[0]}:{child[1]}"] = child_ids[f"{child[0]}:{child[1]}"]
                continue
            a, b = group[0][0], group[-1][1]
            name, theorem = interval_names(a, b)
            namespace = f"Elkies28.NonScalar.GeneratedAggregates.{name}"
            deps = [child_ids[f"{x[0]}:{x[1]}"] for x in group]
            terms = [(x[0], x[1], x[2]) for x in group]
            job = lean_job(f"aggregate:{a}:{b}", f"NonScalar.GeneratedAggregates.{name}",
                           aggregate_dir / f"{name}.lean", deps, build_root, lean_gib,
                           action="render-aggregate",
                           action_data={"start": a, "stop": b, "children": terms,
                                        "namespace": namespace, "theorem": theorem,
                                        "imports": [jobs[dep].module for dep in deps]})
            add_job(jobs, fingerprints, job, environment)
            next_children.append((a, b, f"{namespace}.{theorem}"))
            next_ids[f"{a}:{b}"] = job.id
        children, child_ids = next_children, next_ids
    if len(children) > 1:
        a, b = start, stop
        name, theorem = interval_names(a, b)
        namespace = f"Elkies28.NonScalar.GeneratedAggregates.{name}"
        deps = [child_ids[f"{x[0]}:{x[1]}"] for x in children]
        job = lean_job(f"aggregate:{a}:{b}", f"NonScalar.GeneratedAggregates.{name}",
                       aggregate_dir / f"{name}.lean", deps, build_root, lean_gib,
                       action="render-aggregate",
                       action_data={"start": a, "stop": b, "children": children,
                                    "namespace": namespace, "theorem": theorem,
                                    "imports": [jobs[dep].module for dep in deps]})
        add_job(jobs, fingerprints, job, environment)
        children = [(a, b, f"{namespace}.{theorem}")]
        child_ids = {f"{a}:{b}": job.id}
    require(len(children) == 1 and children[0][0] == start and children[0][1] == stop,
            "final interval is not exact requested coverage")
    dag_hash = canonical_hash({identifier: {"fingerprint": job.fingerprint, "deps": job.deps}
                               for identifier, job in jobs.items()})
    final_id = child_ids[f"{start}:{stop}"]
    return Dag(jobs, final_id, children[0][2].rsplit(".", 1)[-1], leaves,
               column_hashes, dag_hash, environment)


def render_aggregate(job: Job) -> str:
    data = job.action_data
    start, stop = data["start"], data["stop"]
    children = [tuple(child) for child in data["children"]]
    require(children and children[0][0] == start and children[-1][1] == stop,
            "aggregate child coverage mismatch")
    for left, right in zip(children, children[1:]):
        require(left[1] == right[0], "aggregate has a gap")
    proof, final = balanced_terms(children)
    imports = ["NonScalar.OrdinaryPiOn", *data["imports"]]
    require(FORBIDDEN_IMPORT not in imports and all(name != FORBIDDEN_IMPORT for name in imports),
            "forbidden All import")
    lines = ["-- Generated by scripts/non-scalar/drive_non_scalar.py; do not edit.",
             "-- Exact bounded aggregate over prepared column intervals."]
    lines += [f"import {name}" for name in imports]
    lines += ["", f"namespace {data['namespace']}", "", "open Elkies28.NonScalar", "",
              f"theorem {data['theorem']} : OrdinaryPiOn {start} {stop} := by"]
    lines += proof + [f"  exact {final}", "", f"#print axioms {data['theorem']}",
                      "", f"end {data['namespace']}", ""]
    text = "\n".join(lines)
    require(FORBIDDEN_CONSTRUCT.search(text) is None, "forbidden aggregate construct")
    return text


def receipt_path(work_dir: Path, job: Job) -> str | Path:
    safe = re.sub(r"[^A-Za-z0-9_.-]", "__", job.id)
    return work_dir / "receipts" / f"{safe}.json"


def current_hashes(paths: Iterable[str], expected: dict[str, str] | None = None) -> dict[str, str]:
    result = {}
    for name in paths:
        path = Path(name)
        require(path.is_file(), f"missing mutable path: {path}")
        result[name] = CONTENT.digest(path)
        if expected is not None and name in expected:
            require(result[name] == expected[name], f"mutable input changed: {path}")
    return result


def prepare_lean(job: Job, environment: Environment) -> dict[str, Any]:
    require(job.is_lean and job.source and job.output and job.module,
            f"incomplete Lean job: {job.id}")
    closure = environment.closure(job.module, Path(job.source), Path(job.output))
    job.project_closure_digest = closure["closureDigest"]
    compute_fingerprint(job, environment)
    return closure


def source_axiom_requests(source: Path) -> list[str]:
    return AXIOM_COMMAND.findall(source.read_text())


def audit_axiom_log(source: Path, log: Path) -> list[dict[str, Any]]:
    requests = source_axiom_requests(source)
    text = log.read_text()
    reports: dict[str, list[str]] = {}
    for match in AXIOM_DEPENDS.finditer(text):
        name = match.group(1).strip("'")
        axioms = [token.strip() for token in match.group(2).split(",") if token.strip()]
        require(set(axioms) <= STANDARD_AXIOMS, f"forbidden axioms for {name}: {axioms}")
        reports[name] = axioms
    for match in AXIOM_INDEPENDENT.finditer(text):
        reports[match.group(1).strip("'")] = []
    result = []
    for request in requests:
        exact = request if request in reports else None
        suffixes = [name for name in reports if name.endswith("." + request)]
        matches = ([exact] if exact else []) + suffixes
        require(matches, f"missing '#print axioms {request}' output in {log}")
        lean_name = matches[-1]
        result.append({"theorem": request, "leanName": lean_name, "axioms": reports[lean_name]})
    return result


def valid_receipt(job: Job, path: Path, environment: Environment,
                  work_dir: Path, dependency_fingerprints: dict[str, str]) -> dict[str, Any] | None:
    if not path.is_file():
        return None
    try:
        job.dependency_fingerprints = dependency_fingerprints
        closure = prepare_lean(job, environment) if job.is_lean else None
        if job.is_lean:
            compute_fingerprint(job, environment)
        receipt = load_json(path)
        if (receipt.get("schema") != RECEIPT_SCHEMA or
                receipt.get("driverSha256") != DRIVER_SHA256 or receipt.get("id") != job.id or
                receipt.get("fingerprint") != job.fingerprint or
                receipt.get("returnCode") != 0 or receipt.get("status") != "rc0" or
                receipt.get("dependencies") != dependency_fingerprints):
            return None
        if receipt.get("environment") != environment.environment_provenance:
            return None
        for key in ("inputSha256", "staticInputSha256", "outputSha256"):
            records = receipt.get(key, {})
            require(type(records) is dict, "receipt hashes must be objects")
            for name, expected in records.items():
                if not Path(name).is_file() or CONTENT.digest(Path(name)) != expected:
                    return None
        if set(receipt.get("inputSha256", {})) != set(job.runtime_inputs) or \
                set(receipt.get("staticInputSha256", {})) != set(job.static_inputs) or \
                set(receipt.get("outputSha256", {})) != set(job.outputs):
            return None
        if job.is_lean:
            log = Path(receipt["log"])
            if (receipt.get("projectClosureDigest") != closure["closureDigest"] or
                    not log.is_file() or CONTENT.digest(log) != receipt.get("logSha256") or
                    not receipt.get("axiomAuditPassed")):
                return None
            persisted = Path(receipt["projectClosureRecord"])
            if not persisted.is_file() or load_json(persisted) != closure:
                return None
            if audit_axiom_log(Path(job.source or ""), log) != receipt.get("axiomReports"):
                return None
        return receipt
    except (OSError, ValueError, KeyError, TypeError, DriverError, json.JSONDecodeError):
        return None


def exact_lean_command(job: Job, core: int, environment: Environment) -> list[str]:
    require(job.source and job.output and job.project_closure_digest,
            f"unprepared Lean job: {job.id}")
    return ["/usr/bin/taskset", "-c", str(core), "lake", "env", "lean", "-T1",
            "-o", str(Path(job.output).resolve()), str(Path(job.source).resolve())]


class Runner(Protocol):
    def __call__(self, job: Job, core: int | None, log: Path) -> dict[str, Any]: ...


class RealRunner:
    def __init__(self, environment: Environment, timeout: int):
        self.environment = environment
        self.workspace = environment.workspace
        self.timeout = timeout

    def __call__(self, job: Job, core: int | None, log: Path) -> dict[str, Any]:
        if job.is_lean:
            require(core is not None, f"no one-core allocation for {job.id}")
            command = exact_lean_command(job, core, self.environment)
        else:
            command = job.command
        require(command, f"empty command for {job.id}")
        log.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        time_path = log.with_suffix(".time.json")
        wrapped = ["/usr/bin/time", "-v", "-o", str(time_path), *command]
        started = time.monotonic()
        timed_out = False
        group_killed = False
        process_return_code = None
        child_env = os.environ.copy()
        child_env["LEAN_PATH"] = self.environment.lean_path
        child_env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.36.0"
        child_env["LEAN_NUM_THREADS"] = "1"
        children_before = resource.getrusage(resource.RUSAGE_CHILDREN)
        with log.open("w") as stream:
            stream.write("# command " + json.dumps(command) + "\n")
            stream.write("# LEAN_PATH " + json.dumps(self.environment.lean_path) + "\n")
            stream.write("# ELAN_TOOLCHAIN " + json.dumps(child_env["ELAN_TOOLCHAIN"]) + "\n")
            stream.write("# LEAN_NUM_THREADS " + json.dumps(child_env["LEAN_NUM_THREADS"]) + "\n")
            stream.flush()
            process = subprocess.Popen(wrapped, cwd=self.workspace, env=child_env,
                                       stdout=stream, stderr=subprocess.STDOUT,
                                       start_new_session=True)
            try:
                process_return_code = process.wait(timeout=self.timeout)
            except subprocess.TimeoutExpired:
                timed_out = True
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                    group_killed = True
                except ProcessLookupError:
                    pass
                process_return_code = process.wait()
        return_code = 124 if timed_out else int(process_return_code)
        if job.is_lean and return_code == 0:
            # Stat the output even if it never enters a downstream closure: a
            # same-byte rewrite remains distinguishable in the producer receipt.
            binding_fingerprint(job.module or "", Path(job.output or ""))
        elapsed = time.monotonic() - started
        children_after = resource.getrusage(resource.RUSAGE_CHILDREN)
        scheduler_cpu_delta = (children_after.ru_utime + children_after.ru_stime -
                               children_before.ru_utime - children_before.ru_stime)
        rss = None
        group_cpu = None
        if time_path.is_file():
            metrics = time_path.read_text()
            match = re.search(r"Maximum resident set size \(kbytes\): (\d+)", metrics)
            if match:
                rss = int(match.group(1))
            user = re.search(r"User time \(seconds\): ([0-9.]+)", metrics)
            system = re.search(r"System time \(seconds\): ([0-9.]+)", metrics)
            if user is not None and system is not None:
                # /usr/bin/time accounts this command's own descendant tree.
                # RUSAGE_CHILDREN is process-wide and would mix concurrent workers.
                group_cpu = float(user.group(1)) + float(system.group(1))
        if return_code == 0:
            require(rss is not None and group_cpu is not None,
                    f"missing /usr/bin/time resource metrics: {time_path}")
        axiom_reports = None
        if job.is_lean and return_code == 0:
            axiom_reports = audit_axiom_log(Path(job.source or ""), log)
        return {"returnCode": return_code, "processReturnCode": process_return_code,
                "elapsedSeconds": elapsed, "maxRssKiB": rss, "timedOut": timed_out,
                "timeoutSeconds": self.timeout, "processGroupKilled": group_killed,
                "command": command, "leanPath": child_env["LEAN_PATH"],
                "assignedCore": core,
                "processGroupCpuSeconds": group_cpu,
                "processGroupAverageCores": group_cpu / elapsed if group_cpu is not None and elapsed > 0 else None,
                "schedulerChildrenCpuDeltaSeconds": max(0.0, scheduler_cpu_delta),
                "processGroupAccounting": "/usr/bin/time user+system CPU seconds for this command/descendant tree; maximum RSS is its per-process maximum. schedulerChildrenCpuDeltaSeconds is process-wide across concurrent workers and is diagnostic only.",
                "axiomReports": axiom_reports}


def materialize(job: Job, environment: Environment) -> None:
    if job.action == "render-aggregate":
        target = Path(job.source or "")
        if target.exists():
            signature = stat_signature(target)
            before = sha256(target)
            require(stat_signature(target) == signature and sha256(target) == before,
                    f"aggregate source concurrently modified: {target}")
        target.parent.mkdir(parents=True, exist_ok=True)
        temporary = target.with_suffix(".tmp")
        temporary.write_text(render_aggregate(job))
        os.replace(temporary, target)
    elif job.action == "prepared-columns":
        environment.validate_columns()
        atomic_json(Path(job.outputs[0]), {
            "schema": "elkies28-prepared-columns-v1", "count": COLUMN_COUNT + 1,
            "bindingDigest": environment.column_digest,
            "producerFinalReportSha256": environment.column_data.get("finalReportSha256"),
            "environmentManifestSha256": environment.manifest_sha256})


def execute_and_receipt(job: Job, core: int | None, work_dir: Path,
                        runner: Runner, environment: Environment,
                        dependency_fingerprints: dict[str, str]) -> dict[str, Any]:
    started = time.monotonic()
    log = work_dir / "logs" / (Path(receipt_path(work_dir, job)).stem + ".log")
    result: dict[str, Any] = {}
    before: dict[str, Any] | None = None
    runtime_hashes: dict[str, str] = {}
    output_hashes: dict[str, str] = {}
    static_hashes: dict[str, str] = {}
    axiom_reports = None
    closure_path = None
    try:
        job.dependency_fingerprints = dependency_fingerprints
        static_hashes = current_hashes(job.static_inputs, job.static_inputs)
        materialize(job, environment)
        if job.is_lean:
            require(job.output is not None, "missing private Lean output")
            Path(job.output).parent.mkdir(parents=True, exist_ok=True)
            before = prepare_lean(job, environment)
            closure_path = environment.persist_closure(work_dir, before)
        else:
            compute_fingerprint(job, environment)
        runtime_hashes = current_hashes(job.runtime_inputs)
        result = runner(job, core, log)
        if job.is_lean:
            after = environment.closure(job.module or "", Path(job.source or ""),
                                        Path(job.output or ""))
            require(after["closureDigest"] == (before or {})["closureDigest"],
                    f"project source/import artifact changed while executing {job.id}")
        runtime_hashes = current_hashes(job.runtime_inputs)
        static_hashes = current_hashes(job.static_inputs, job.static_inputs)
        output_hashes = current_hashes(job.outputs)
        return_code = int(result.get("returnCode", 1))
        axiom_reports = result.get("axiomReports")
        if return_code == 0 and job.is_lean and axiom_reports is None:
            raise DriverError(f"Lean RC0 without actual axiom-log audit: {job.id}")
        status = "rc0" if return_code == 0 else "failed"
    except Exception as error:
        result = {**result, "returnCode": 125, "error": f"{type(error).__name__}: {error}"}
        runtime_hashes = current_hashes((name for name in job.runtime_inputs if Path(name).is_file()))
        output_hashes = current_hashes((name for name in job.outputs if Path(name).is_file()))
        static_hashes = current_hashes((name for name in job.static_inputs if Path(name).is_file()))
        return_code, status = 125, "failed"
    receipt = {
        "schema": RECEIPT_SCHEMA, "driverSha256": DRIVER_SHA256,
        "id": job.id, "kind": job.kind, "module": job.module,
        "fingerprint": job.fingerprint, "dependencies": dependency_fingerprints,
        "status": status, "returnCode": return_code,
        "processReturnCode": result.get("processReturnCode"),
        "timedOut": bool(result.get("timedOut", False)),
        "timeoutSeconds": result.get("timeoutSeconds"),
        "processGroupKilled": bool(result.get("processGroupKilled", False)),
        "elapsedSeconds": result.get("elapsedSeconds", time.monotonic() - started),
        "maxRssKiB": result.get("maxRssKiB"),
        "processGroupCpuSeconds": result.get("processGroupCpuSeconds"),
        "processGroupAverageCores": result.get("processGroupAverageCores"),
        "processGroupAccounting": result.get("processGroupAccounting"),
        "axiomAuditPassed": job.is_lean and axiom_reports is not None,
        "axiomReports": axiom_reports, "allowedAxioms": sorted(STANDARD_AXIOMS),
        "environment": environment.environment_provenance,
        "projectClosureDigest": job.project_closure_digest,
        "projectClosureRecord": str(closure_path) if closure_path else None,
        "projectModuleCount": len(before["modules"]) if before else None,
        "externalArtifactIdCount": len(before["externalArtifactIds"]) if before else None,
        "reserveGiB": job.reserve_gib, "core": core,
        "command": result.get("command", job.command), "leanPath": result.get("leanPath"),
        "sourceSha256": runtime_hashes.get(job.source or ""),
        "inputSha256": runtime_hashes, "staticInputSha256": static_hashes,
        "outputSha256": output_hashes, "artifactSha256": output_hashes.get(job.output or ""),
        "log": str(log), "logSha256": CONTENT.digest(log) if log.is_file() else None,
        "error": result.get("error"),
    }
    path = Path(receipt_path(work_dir, job))
    atomic_json(path, receipt)
    if status != "rc0":
        raise DriverError(f"{job.id} failed; see {path} and {log}")
    return receipt


class Scheduler:
    def __init__(self, dag: Dag, work_dir: Path, max_workers: int,
                 lean_gib: int, job_budget: int, runner: Runner,
                 cpu_ids: list[int] | None = None):
        require(1 <= max_workers, "max-workers must be positive")
        require(0 <= job_budget, "jobs budget must be nonnegative")
        require(1 <= lean_gib <= RESERVATION_GIB, "oversize Lean reservation")
        self.dag, self.work_dir, self.runner = dag, work_dir, runner
        self.max_workers = min(max_workers, 3)
        self.lean_gib = lean_gib
        self.job_budget = job_budget
        self.cpu_count = min(self.max_workers, 3, RESERVATION_GIB // lean_gib, len(cpu_ids or []))
        require(self.cpu_count >= 1, "no Lean job fits reservation or has a pinned CPU")
        self.cpu_ids = (cpu_ids or list(range(self.cpu_count)))[:self.cpu_count]
        require(self.cpu_ids and len(set(self.cpu_ids)) == len(self.cpu_ids),
                "one-core CPU identifiers must be unique")

    def run(self) -> dict[str, Any]:
        pending = set(self.dag.jobs)
        succeeded: dict[str, dict[str, Any]] = {}
        blocked: dict[str, str] = {}
        running: dict[concurrent.futures.Future, tuple[Job, int | None, dict[str, str]]] = {}
        used_gib = executed = cached = 0
        failure: str | None = None
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.max_workers) as pool:
            while pending or running:
                progressed = False
                for identifier in list(self.dag.jobs):
                    if identifier not in pending:
                        continue
                    job = self.dag.jobs[identifier]
                    if any(dep in blocked for dep in job.deps):
                        blocked[identifier] = "dependency failed"
                        pending.remove(identifier)
                        progressed = True
                        continue
                    if not all(dep in succeeded for dep in job.deps):
                        continue
                    deps = {dep: succeeded[dep]["fingerprint"] for dep in job.deps}
                    cached_receipt = valid_receipt(job, Path(receipt_path(self.work_dir, job)),
                                                   self.dag.environment, self.work_dir, deps)
                    if cached_receipt is not None:
                        succeeded[identifier] = cached_receipt
                        pending.remove(identifier)
                        cached += 1
                        progressed = True
                        continue
                    if failure or executed >= self.job_budget or len(running) >= self.max_workers:
                        continue
                    if used_gib + job.reserve_gib > RESERVATION_GIB:
                        continue
                    core = None
                    if job.is_lean:
                        occupied = {value[1] for value in running.values()}
                        core = next((cpu for cpu in self.cpu_ids if cpu not in occupied), None)
                        if core is None:
                            continue
                    pending.remove(identifier)
                    used_gib += job.reserve_gib
                    executed += 1
                    future = pool.submit(execute_and_receipt, job, core, self.work_dir,
                                         self.runner, self.dag.environment, deps)
                    running[future] = (job, core, deps)
                    progressed = True
                if running:
                    done, _ = concurrent.futures.wait(list(running),
                                                      return_when=concurrent.futures.FIRST_COMPLETED)
                    for future in done:
                        job, _core, _deps = running.pop(future)
                        used_gib -= job.reserve_gib
                        try:
                            succeeded[job.id] = future.result()
                        except Exception as error:
                            failure = str(error)
                            blocked[job.id] = failure
                    progressed = True
                elif not progressed:
                    break
                if failure:
                    while running:
                        done, _ = concurrent.futures.wait(list(running),
                                                          return_when=concurrent.futures.FIRST_COMPLETED)
                        for future in done:
                            job, _core, _deps = running.pop(future)
                            used_gib -= job.reserve_gib
                            try:
                                succeeded[job.id] = future.result()
                            except Exception:
                                blocked[job.id] = failure
                    break
        if failure:
            # Mark the failed job's complete dependent frontier blocked.  Independent
            # pending work remains pending (never starts after the first failure).
            for identifier, job in self.dag.jobs.items():
                if identifier in pending and any(dep in blocked for dep in job.deps):
                    blocked[identifier] = "dependency failed"
                    pending.remove(identifier)
        final_receipt = succeeded.get(self.dag.final_id)
        return {"complete": final_receipt is not None and not pending and not blocked,
                "finalJob": self.dag.final_id, "finalTheorem": self.dag.final_theorem,
                "finalReceiptValid": final_receipt is not None,
                "executed": executed, "cached": cached, "pending": len(pending),
                "blocked": len(blocked), "failure": failure, "jobBudget": self.job_budget,
                "jobBudgetExhausted": executed >= self.job_budget and bool(pending),
                "peakReservationLimitGiB": RESERVATION_GIB,
                "maxWorkers": self.max_workers, "maxLeanWorkers": self.cpu_count}


def dry_run_summary(dag: Dag, start: int, stop: int, work_dir: Path,
                    max_workers: int, lean_gib: int, jobs_budget: int) -> dict[str, Any]:
    counts = Counter(job.kind for job in dag.jobs.values())
    environment = dag.environment
    return {
        "schema": "elkies28-non-scalar-dag-dry-run-v3", "dryRun": True,
        "start": start, "stop": stop, "rows": stop - start, "leafSize": LEAF_SIZE,
        "leafCount": len(dag.leaf_intervals), "firstLeaf": dag.leaf_intervals[0],
        "lastLeaf": dag.leaf_intervals[-1], "jobCounts": dict(sorted(counts.items())),
        "totalJobs": len(dag.jobs), "dagSha256": dag.dag_hash,
        "driverSha256": DRIVER_SHA256, "environmentManifestSha256": environment.manifest_sha256,
        "lakeSetupRequired": False, "usesLeanPath": True,
        "capturedLeanPathEntryCount": len(environment.captured_lean_path.split(os.pathsep)),
        "effectiveLeanPath": environment.lean_path,
        "sharedArtifactCount": len(environment.generic_artifacts),
        "sharedArtifactDigest": environment.shared_digest,
        "columnPolicy": "exact prepared Common plus 93 block bindings; zero redundant global compile jobs",
        "preparedColumnBindingCount": len(environment.column_bindings),
        "preparedColumnBindingDigest": environment.column_digest,
        "productionReady": environment.preparation.get("productionReady", False),
        "genuineQueryReceipts": environment.preparation.get("genuineQueryReceipts", []),
        "defaultProductionWorkers": 1,
        "forbiddenModule": FORBIDDEN_IMPORT, "leanReserveGiB": lean_gib,
        "totalReserveGiB": RESERVATION_GIB, "headroomGiB": HEADROOM_GIB,
        "maxWorkers": min(max_workers, 3),
        "maxLeanWorkers": min(3, RESERVATION_GIB // lean_gib), "jobsBudget": jobs_budget,
        "receiptValidation": "not attempted in dry-run; generated file bytes are never fabricated",
        "projectClosure": "recursively resolved and byte-verified before every execution or cache reuse",
        "remainingExecutionPrecondition": "authenticated 938 generic W bindings and 94 verified private column bindings; no W global-column query required",
        "genericSourceBindingCount": len(environment.mirrors),
        "finalJob": dag.final_id, "finalTheorem": dag.final_theorem,
        "proofBoundary": "dry-run only; no generation or Lean verification performed",
    }


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    available = sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else [0]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, required=True)
    parser.add_argument("--stop", type=int, required=True)
    parser.add_argument("--dry-run", action="store_true", help="validate pins and print DAG; write nothing")
    parser.add_argument("--jobs", type=int, default=0,
                        help="maximum new jobs; zero only validates cached receipts")
    parser.add_argument("--max-workers", type=int, default=1,
                        help="default 1 while root has external Lean workers; explicitly choose up to 3 only when they finish")
    parser.add_argument("--lean-reserve-gib", type=int, default=DEFAULT_LEAN_GIB)
    parser.add_argument("--work-dir", type=Path, default=ROOT / ".scratch/non-scalar-driver")
    parser.add_argument("--root", type=Path, default=ROOT,
                        help="trusted repository root; its proof directory is authoritative")
    parser.add_argument("--environment-manifest", type=Path,
                        default=ROOT / ".scratch/non-scalar-environment/manifest.json")
    parser.add_argument("--workspace", type=Path,
                        default=ROOT / ".scratch/non-scalar-main/verify/workspace")
    parser.add_argument("--build-root", type=Path, default=ROOT / ".scratch/non-scalar-driver/build")
    parser.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT_SECONDS,
                        help="per-process timeout; kill and reap the separate process group")
    parser.add_argument("--cpu-ids", type=int, nargs="+", default=None,
                        help="explicit physical CPU ids; at most one Lean process per id")
    args = parser.parse_args(argv)
    if args.cpu_ids is not None:
        require(0 < len(args.cpu_ids) <= 3, "--cpu-ids accepts one to three physical ids")
        require(set(args.cpu_ids) <= set(available), "--cpu-ids must belong to current affinity")
        args.cpu_ids = sorted(set(args.cpu_ids))
    else:
        args.cpu_ids = available[:3]
    if not (0 <= args.start < args.stop <= NON_SCALAR_ROWS):
        parser.error("require 0 <= start < stop <= 133640")
    if args.jobs < 0:
        parser.error("--jobs must be nonnegative")
    if not (1 <= args.max_workers <= 3):
        parser.error("--max-workers must be within 1..3")
    if not (1 <= args.lean_reserve_gib <= RESERVATION_GIB):
        parser.error("--lean-reserve-gib must be within 1..24")
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    return args


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    try:
        work_dir = args.work_dir.resolve()
        environment = load_environment(args.environment_manifest.resolve(), args.root.resolve(),
                                       args.workspace.resolve(), args.build_root.resolve())
        dag = build_dag(args.start, args.stop, work_dir, args.build_root.resolve(),
                        environment, args.lean_reserve_gib)
        if not args.dry_run:
            require(environment.preparation.get("productionReady") is True and
                    environment.preparation.get("genuineQueryReceipts"),
                    "production requires authenticated source-bound Lake queries; dry-run alone is not proof execution")
        if args.dry_run:
            print(json.dumps(dry_run_summary(dag, args.start, args.stop, work_dir,
                                             args.max_workers, args.lean_reserve_gib,
                                             args.jobs), indent=2, sort_keys=True))
            return 0
        if args.jobs:
            work_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
        runner = RealRunner(environment, args.timeout)
        result = Scheduler(dag, work_dir, args.max_workers, args.lean_reserve_gib,
                           args.jobs, runner, args.cpu_ids).run()
        result.update({"schema": "elkies28-non-scalar-dag-run-v3",
                       "dagSha256": dag.dag_hash, "start": args.start, "stop": args.stop})
        if args.jobs or (work_dir / "receipts").exists():
            atomic_json(work_dir / "last-run.json", result)
        print(json.dumps(result, indent=2, sort_keys=True))
        return 1 if result["failure"] else 0
    except (DriverError, OSError, ValueError, KeyError, TypeError, json.JSONDecodeError) as error:
        print(f"driver error: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
