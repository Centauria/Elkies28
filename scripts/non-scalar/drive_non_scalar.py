#!/usr/bin/env python3
"""Resumable, content-bound DAG driver for the bounded non-scalar proof.

Lean jobs use an authenticated environment manifest, never synthesized Lake
``--setup`` JSON. A companion preparer snapshots every generic and prepared
project module's complete frozen artifact bundle into one unified private
overlay. Project imports resolve only to that overlay or to a generated DAG
output; neither the mutable workspace nor the old column root is a runtime Lean
fallback. The pinned Lean executable is invoked directly because ``lake env``
prepends workspace search roots.

Only aligned 100-row (or exact boundary-partial) leaves are generated.  At most
three physically pinned, one-core Lean jobs run at once, while Python/source/
audit jobs have a separate bounded worker class (16 by default) in the same
executor. All jobs share 24 GiB of reservations, retaining seven GiB of a
31-GiB budget and at least one GiB for Python work. The verified prepared Common
and 93 column-block oleans are inputs, not 94 redundant jobs. GeneratedColumns.All
is forbidden everywhere. A dry run performs preparation validation but writes
nothing and does not require not-yet-generated row sources.
"""
from __future__ import annotations

import argparse
from collections import Counter, OrderedDict
from dataclasses import dataclass, field
import concurrent.futures
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Callable, Iterable, Protocol

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / "scripts" / "non-scalar"
# The controller remains a private copy, but uses only the reviewed Root packer
# and publication APIs.  No external batch-generation CLI is needed: the source
# plan hash is deliberately computed after its DAG dependencies have completed.
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))
import generate_non_scalar_batch as batch_packer
import batch_publication as batch_publisher

NON_SCALAR_ROWS = 133640
LEAF_SIZE = 100
COLUMN_COUNT = 93
TOTAL_GIB = 31
HEADROOM_GIB = 7
RESERVATION_GIB = TOTAL_GIB - HEADROOM_GIB
DEFAULT_LEAN_GIB = 8
DEFAULT_MAX_WORKERS = 2
DEFAULT_PYTHON_WORKERS = 16
MAX_PYTHON_WORKERS = 32
PYTHON_HEADROOM_GIB = 1
DEFAULT_TIMEOUT_SECONDS = 900
CACHE_ENTRIES = 65536
MAX_PATH_BYTES = 4096
RECEIPT_SCHEMA = "elkies28-non-scalar-dag-receipt-v4"
ENVIRONMENT_SCHEMA = "elkies28-non-scalar-environment-v3-frozen-module-bundles"
PRODUCTION_LEAN_EXECUTABLE = Path(
    "/home/centauria/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
PRODUCTION_LEAN_SHA256 = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
PRODUCTION_LEAN_VERSION = (
    "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit "
    "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)")
BATCH_PACKER = SCRIPTS / "generate_non_scalar_batch.py"
BATCH_PUBLISHER = SCRIPTS / "batch_publication.py"
BATCH_INDEPENDENT_CHECKER = ROOT / batch_publisher.INDEPENDENT_CHECKER_RELATIVE
BATCH_PACKER_SHA256 = "25ad842eadf0e27cec2cbbdd6de5679a9ceecffdff36239bd5dce46a73eca823"
BATCH_CHECKER_TIMEOUT = 300
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
AXIOM_COMMAND = re.compile(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$")
NAMESPACE_COMMAND = re.compile(r"(?m)^\s*namespace\s+([A-Za-z0-9_.']+)\s*$")
AXIOM_DEPENDS = re.compile(
    r"(?m)^\s*'?([A-Za-z0-9_.']+?)'?\s+depends on axioms:\s*\[([^]]*)\]")
AXIOM_INDEPENDENT = re.compile(
    r"(?m)^\s*'?([A-Za-z0-9_.']+?)'?\s+does not depend on any axioms\s*$")
FORBIDDEN_IMPORT = "NonScalar.GeneratedColumns.All"
FORBIDDEN_CONSTRUCT = re.compile(
    r"\b(?:axiom|sorry|admit|postulate|native_decide|unsafe|opaque|implemented_by)\b")
HEARTBEAT_RE = re.compile(r"\bset_option\s+maxHeartbeats\b[^\n]*")
REC_DEPTH_RE = re.compile(
    r"(?m)^[ \t]*set_option[ \t]+maxRecDepth[ \t]+([0-9]+)([ \t]+in)?[ \t]*$")
REC_DEPTH_COMMAND_RE = re.compile(r"\bset_option\s+maxRecDepth\b[^\n]*")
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
        before_stat = path.stat()
        before = sha256(path)
        require(read_stat_stable(before_stat, path.stat()) and sha256(path) == before,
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
    before_stat = path.stat()
    actual_sha = CONTENT.verify(path, expected_sha) if expected_sha else CONTENT.digest(path)
    after_stat = path.stat()
    require(read_stat_stable(before_stat, after_stat),
            f"artifact stat changed while reading: {path}")
    after = stat_signature(path)
    result = {"namespace": module, "path": str(path), "stat": list(after),
              "statSignature": list(after), "size": after[4], "sizeBytes": after[4],
              "sha256": actual_sha}
    result["bindingDigest"] = canonical_hash(result)
    return result


def artifact_bundle_binding(module: str, primary: Path,
                            expected: dict[str, Any] | None = None, *,
                            require_complete_module_system: bool = False) -> dict[str, Any]:
    """Hash/stat-bind every exact-base sibling Lean may load for one module."""
    require(MODULE_RE.fullmatch(module) is not None and primary.name.endswith(".olean"),
            f"invalid primary bundle artifact: {primary}")
    primary = primary.resolve()
    base = primary.with_suffix("")
    expected_files = expected.get("files", []) if expected is not None else []
    require(type(expected_files) is list, f"invalid bundle file ledger: {module}")
    if expected is not None:
        require(Path(expected.get("primary", "")) == primary and
                expected.get("module") == module,
                f"bundle primary/module mismatch: {module}")
    expected_by_name = {item.get("relativePath"): item for item in expected_files}
    require(len(expected_by_name) == len(expected_files) and
            all(type(name) is str for name in expected_by_name),
            f"duplicate/invalid bundle relative path: {module}")
    actual_paths: list[Path] = []
    for candidate in sorted(primary.parent.iterdir(), key=lambda path: path.name):
        if not candidate.name.startswith(base.name + "."):
            continue
        require(not candidate.is_symlink() and candidate.is_file(),
                f"bundle companion is not a non-symlink regular file: {candidate}")
        require(PART_RE.search(candidate.name) is None,
                f"partial file in artifact bundle: {candidate}")
        actual_paths.append(candidate)
    require(primary in actual_paths, f"missing primary bundle artifact: {primary}")
    actual_names = [path.name for path in actual_paths]
    if expected is not None:
        require(set(actual_names) == set(expected_by_name),
                f"bundle file set changed or has an unledgered sibling: {module}: {actual_names}")
    files: list[dict[str, Any]] = []
    for path in actual_paths:
        old = expected_by_name.get(path.name, {})
        identity = binding_fingerprint(module, path, old.get("sha256"))
        if expected is not None:
            require(identity["statSignature"] == old.get("statSignature"),
                    f"bundle companion stat changed: {path}")
        files.append({**identity, "relativePath": path.name})
    names = set(actual_names)
    if require_complete_module_system:
        require((base.name + ".olean.server" in names) ==
                (base.name + ".olean.private" in names),
                f"incomplete generated module-system server/private bundle: {module}")
    digest_payload = {"module": module, "files": files}
    result = {"schema": "elkies28-lean-module-artifact-bundle-v1",
              "module": module, "primary": str(primary),
              "primarySha256": next(item["sha256"] for item in files
                                    if Path(item["path"]) == primary),
              "files": files, "bundleDigest": canonical_hash(digest_payload)}
    if expected is not None:
        require(expected.get("bundleDigest") == result["bundleDigest"] and
                expected.get("primarySha256") == result["primarySha256"],
                f"artifact bundle digest mismatch: {module}")
    return result


def stat_signature(path: Path) -> tuple[int, ...]:
    stat = path.stat()
    require(stat.st_mode & 0o170000 == 0o100000 and not path.is_symlink(),
            f"not a non-symlink regular file: {path}")
    return (stat.st_dev, stat.st_ino, stat.st_mode, stat.st_nlink, stat.st_size,
            stat.st_mtime_ns, stat.st_ctime_ns)


def read_stat_stable(before: os.stat_result, after: os.stat_result) -> bool:
    """Ignore atime/ctime bookkeeping; callers authenticate the actual bytes."""
    stable = (before.st_dev, before.st_ino, before.st_mode, before.st_nlink,
              before.st_size, before.st_mtime_ns, before.st_uid, before.st_gid)
    current = (after.st_dev, after.st_ino, after.st_mode, after.st_nlink,
               after.st_size, after.st_mtime_ns, after.st_uid, after.st_gid)
    return stable == current


class ProductionLock:
    """Serialize every writer sharing Root/W/build/receipt directories.

    Locking directory descriptors avoids adding lock files to proof trees. The
    canonical sorted order prevents deadlocks when invocations use different
    work directories. Non-cooperating external writers are still forbidden by
    the pre/post byte and stat checks.
    """

    def __init__(self, root: Path, workspace: Path, build_root: Path,
                 work_dir: Path, *, blocking: bool = True):
        self.directories = sorted({path.resolve() for path in (
            root / "proof", workspace / "proof", build_root, work_dir)}, key=str)
        self.blocking = blocking
        self.descriptors: list[int] = []

    def __enter__(self) -> "ProductionLock":
        try:
            for directory in self.directories:
                require(directory.is_dir(), f"missing production lock directory: {directory}")
                descriptor = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
                self.descriptors.append(descriptor)
                flags = fcntl.LOCK_EX | (0 if self.blocking else fcntl.LOCK_NB)
                try:
                    fcntl.flock(descriptor, flags)
                except BlockingIOError as error:
                    raise DriverError(f"production lock is held: {directory}") from error
            return self
        except Exception:
            self.close()
            raise

    def close(self) -> None:
        while self.descriptors:
            descriptor = self.descriptors.pop()
            try:
                fcntl.flock(descriptor, fcntl.LOCK_UN)
            finally:
                os.close(descriptor)

    def __exit__(self, exc_type: Any, exc: Any, traceback: Any) -> None:
        self.close()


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
        before_stat = path.stat()
        signature = stat_signature(path)
        key = str(path)
        with self.lock:
            old = self.entries.get(key)
            if old is not None and old[0] == signature:
                self.entries.move_to_end(key)
                return old[1]
        digest = sha256(path)
        after_stat = path.stat()
        require(read_stat_stable(before_stat, after_stat),
                f"file changed while hashing: {path}")
        after_signature = stat_signature(path)
        with self.lock:
            self.entries[key] = (after_signature, digest)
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
    heartbeats: tuple[str, ...] = ()
    # (source line, fixed literal, declaration-local `in`) for audit only.
    rec_depths: tuple[tuple[int, int, bool], ...] = ()


def local_rec_depth_audit(record: "SourceRecord") -> list[dict[str, Any]]:
    return [{"line": line, "value": value,
             "scope": "declaration" if declaration_local else "source-section"}
            for line, value, declaration_local in record.rec_depths]


def strip_lean_comments(text: str) -> str:
    """Remove comments and literal payloads, preserving newline locations.

    The full original bytes remain the receipt hash.  Only lexical source code is
    scanned for imports, forbidden declarations, and #print requests; prose such
    as 'no native_decide' in a doc comment is not a Lean command.
    """
    out: list[str] = []
    i = 0
    block_depth = 0
    line_comment = False
    string = False
    character = False
    while i < len(text):
        if line_comment:
            if text[i] == "\n":
                line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
        elif block_depth:
            if text.startswith("/-", i):
                block_depth += 1
                out.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                block_depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif string or character:
            # String/character payloads are values, not declarations or imports.
            # Elide them just as comments, without changing line locations.
            char = text[i]
            out.append("\n" if char == "\n" else " ")
            i += 1
            if char == "\\" and i < len(text):
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            elif string and char == '"':
                string = False
            elif character and char == "'":
                character = False
        elif text.startswith("--", i):
            line_comment = True
            out.extend("  ")
            i += 2
        elif text.startswith("/-", i):
            block_depth = 1
            out.extend("  ")
            i += 2
        elif text[i] == '"':
            string = True
            out.append(text[i])
            i += 1
        elif text[i] == "'" and i + 2 < len(text) and text[i + 2] == "'":
            character = True
            out.append(text[i])
            i += 1
        else:
            out.append(text[i])
            i += 1
    require(block_depth == 0 and not string and not character,
            "unterminated Lean block comment/string/character literal")
    return "".join(out)


class SourceCache:
    def __init__(self, capacity: int = 8192):
        self.capacity = capacity
        self.entries: OrderedDict[str, tuple[tuple[int, ...], SourceRecord]] = OrderedDict()
        self.lock = threading.Lock()

    def read(self, path: Path, *, allow_inherited_heartbeats: bool = False) -> SourceRecord:
        before_stat = path.stat()
        signature = stat_signature(path)
        key = str(path)
        with self.lock:
            old = self.entries.get(key)
            if old and old[0] == signature:
                record = old[1]
                require(allow_inherited_heartbeats or not record.heartbeats,
                        f"forbidden proof construct/heartbeat override in {path}")
                self.entries.move_to_end(key)
                return record
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        raw_text = data.decode("utf-8")
        code_text = strip_lean_comments(raw_text)
        imports = tuple(IMPORT_RE.findall(code_text))
        heartbeats = tuple(HEARTBEAT_RE.findall(code_text))
        rec_depths = tuple((code_text.count("\n", 0, match.start()) + 1,
                            int(match.group(1)), match.group(2) is not None)
                           for match in REC_DEPTH_RE.finditer(code_text))
        require(len(rec_depths) == len(REC_DEPTH_COMMAND_RE.findall(code_text)),
                f"non-literal or unsupported maxRecDepth declaration in {path}")
        require(FORBIDDEN_IMPORT not in imports,
                f"GeneratedColumns.All forbidden in {path}")
        require(FORBIDDEN_CONSTRUCT.search(code_text) is None,
                f"forbidden proof construct/heartbeat override in {path}")
        require(allow_inherited_heartbeats or not heartbeats,
                f"forbidden proof construct/heartbeat override in {path}")
        after_stat = path.stat()
        require(read_stat_stable(before_stat, after_stat),
                f"source changed while reading: {path}")
        record = SourceRecord(digest, imports, heartbeats, rec_depths)
        with self.lock:
            self.entries[key] = (stat_signature(path), record)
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
        if self.data.get("schema") in {"elkies28-non-scalar-environment-v1",
                                       "elkies28-non-scalar-environment-v2-unified-overlay"}:
            raise DriverError("split-root or olean-only environment is unsupported; prepare complete frozen module bundles")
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
        self.artifact_root = (self.build_root / "lib" / "lean").resolve()
        require(Path(self.data.get("unifiedArtifactRoot", "")).resolve() == self.artifact_root,
                "unified artifact root does not equal selected private build root/lib/lean")
        self.project_roots = [{"id": "unified-overlay", "path": self.artifact_root,
                               "priority": 0, "kind": "frozen-overlay-and-generated-output"}]
        declared_roots = self.data.get("projectArtifactRoots", [])
        require(declared_roots == [{"id": "unified-overlay", "path": str(self.artifact_root),
                                    "priority": 0,
                                    "kind": "frozen-overlay-and-generated-output"}],
                "split or undeclared project artifact roots are forbidden")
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
        toolchain_root = Path(toolchain.get("root", "")).resolve()
        install_value = toolchain.get("installRoot")
        require(install_value is None or
                (type(install_value) is str and bool(install_value)),
                "toolchain installRoot must be a nonempty path when present")
        # Older private fake manifests used root as the install root.  Real
        # prepared manifests explicitly separate the captured lib/lean root
        # from the installation containing bin/lean; neither is guessed from
        # a mutable executable path.
        toolchain_install_root = (Path(install_value).resolve() if install_value is not None
                                  else toolchain_root)
        if install_value is not None:
            require(toolchain_root == toolchain_install_root / "lib" / "lean" and
                    Path(toolchain.get("libraryRoot", "")).resolve() == toolchain_root,
                    "toolchain library/install roots are inconsistent")
        self.lean_executable = Path(toolchain.get("executable", "")).resolve()
        require(self.lean_executable == toolchain_install_root / "bin" / "lean" and
                self.lean_executable.is_file(),
                "manifest Lean executable is not the pinned toolchain bin/lean")
        require(sha256(self.lean_executable) == toolchain.get("executableSha256"),
                "pinned Lean executable digest differs from manifest")
        if self.root == ROOT:
            require(self.lean_executable == PRODUCTION_LEAN_EXECUTABLE and
                    toolchain.get("executableSha256") == PRODUCTION_LEAN_SHA256 and
                    version == PRODUCTION_LEAN_VERSION,
                    "production Lean executable/version does not match the independent pin")
        require(Path(capture["leanPath"][-1]).resolve() == toolchain_root,
                "last captured root is not the pinned Lean library root")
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
            require(not (root / "NonScalar").exists() and
                    not (root / "NonScalar.olean").exists(),
                    f"external root has a colliding NonScalar package: {root}")
        self.generic_artifacts = self.data.get("genericArtifacts", [])
        require(type(self.generic_artifacts) is list, "genericArtifacts must be a list")
        self.generic_by_id: dict[str, dict[str, Any]] = {}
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
            # Preserve the legacy last-wins ID lookup, but do not rebuild a
            # 134k-entry dictionary for every receipt/closure verification.
            # These manifest records are immutable after Environment init;
            # CONTENT.verify below still rechecks the current file every time.
            self.generic_by_id[record["id"]] = record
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
        self.generic_exact_base: dict[tuple[str, str], list[dict[str, Any]]] = {}
        for record in self.generic_artifacts:
            path = Path(record["path"])
            key = (str(path.parent), path.name.split(".", 1)[0])
            self.generic_exact_base.setdefault(key, []).append(record)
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
        unified = self.data.get("unifiedBindings", [])
        require(type(unified) is list, "unifiedBindings must be a list")
        self.unified_bindings: dict[str, dict[str, Any]] = {}
        self.generated_bindings: dict[str, dict[str, Any]] = {}
        for record in unified:
            module = record.get("module")
            require(type(module) is str and MODULE_RE.fullmatch(module) is not None and
                    module not in self.unified_bindings,
                    f"duplicate/invalid unified binding: {module}")
            artifact = Path(record.get("artifact", ""))
            require(artifact == module_path(self.artifact_root, module) and
                    within(artifact.resolve(), self.artifact_root),
                    f"unified artifact outside its exact module path: {module}")
            require(record.get("artifactSha256") == record.get("originArtifactSha256"),
                    f"unified snapshot differs from its recorded origin: {module}")
            if module in self.mirrors:
                mirror = self.mirrors[module]
                require(record.get("kind") == "genuine-query" and
                        Path(record.get("originArtifact", "")) == Path(mirror["artifact"]) and
                        record.get("originArtifactSha256") == mirror.get("artifactSha256") and
                        Path(record.get("source", "")) == Path(mirror["rootSource"]) and
                        Path(record.get("workspaceSource", "")) == Path(mirror["source"]) and
                        record.get("sourceSha256") == mirror.get("rootSourceSha256") ==
                        mirror.get("sha256"),
                        f"unified genuine-query provenance mismatch: {module}")
            elif module in self.column_bindings:
                column = self.column_bindings[module]
                require(record.get("kind") == "prepared-column" and
                        Path(record.get("originArtifact", "")) == Path(column["artifact"]) and
                        record.get("originArtifactSha256") == column.get("artifactSha256") and
                        Path(record.get("source", "")) == Path(column["source"]) and
                        record.get("sourceSha256") == column.get("sourceSha256"),
                        f"unified prepared-column provenance mismatch: {module}")
            else:
                raise DriverError(f"unified binding has no genuine-query/column origin: {module}")
            bundle = record.get("artifactBundle")
            require(type(bundle) is dict and bundle.get("primary") == str(artifact) and
                    bundle.get("primarySha256") == record.get("artifactSha256") and
                    type(bundle.get("files")) is list,
                    f"missing unified complete artifact bundle: {module}")
            primary_items = [item for item in bundle["files"]
                             if item.get("relativePath") == artifact.name]
            require(len(primary_items) == 1 and
                    primary_items[0].get("statSignature") == record.get("copyStat") and
                    primary_items[0].get("sizeBytes") == record.get("artifactBytes"),
                    f"unified primary/bundle binding mismatch: {module}")
            origin_primary = Path(record.get("originArtifact", ""))
            origin_root = (self.workspace / ".lake/build/lib/lean").resolve() \
                if module in self.mirrors else Path(self.column_data["legacyArtifactRoot"]).resolve()
            expected_origin = origin_root / Path(module.replace(".", "/") + ".olean")
            require(origin_primary == expected_origin,
                    f"unified origin primary escapes exact bound root: {module}")
            for item in bundle["files"]:
                relative_name = item.get("relativePath")
                origin_file = Path(item.get("originArtifact", ""))
                require(type(relative_name) is str and
                        origin_file == origin_primary.parent / relative_name and
                        relative_name.startswith(expected_origin.with_suffix("").name + ".") and
                        item.get("originArtifactSha256") == item.get("sha256"),
                        f"unified companion origin/base mismatch: {module}: {relative_name}")
            self.unified_bindings[module] = record
        require(set(self.unified_bindings) == set(self.mirrors) | set(self.column_bindings),
                "unified overlay does not cover exactly the genuine query and prepared columns")
        require(self.data.get("unifiedBindingDigest") == canonical_hash(unified),
                "unified binding digest mismatch")
        forbidden_runtime_roots = {
            (self.workspace / ".lake/build/lib/lean").resolve(),
            Path(self.column_data.get("legacyArtifactRoot", "")).resolve(),
        }
        runtime_captured = [item for item in captured_roots
                            if Path(item).resolve() not in forbidden_runtime_roots | {self.artifact_root}]
        for item in runtime_captured:
            root = Path(item).resolve()
            require(not (root / "NonScalar").exists() and not (root / "NonScalar.olean").exists(),
                    f"captured runtime root has a colliding NonScalar package: {root}")
        self.runtime_captured_lean_path = runtime_captured
        self.lean_path = os.pathsep.join([str(self.artifact_root)] + runtime_captured)
        self.preparation = self.data.get("prepare_environment", {})
        if self.preparation:
            require(self.preparation.get("artifactPolicy") ==
                    "unified-frozen-overlay-only",
                    "unknown unified artifact policy")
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
            # Snapshot artifacts deliberately do not track later mutable W rebuilds.
            # The original genuine-query path+SHA remains provenance, while both
            # current Root and W SOURCE files must still match the frozen bytes.
            for mirror in self.mirrors.values():
                require(Path(mirror["rootSource"]) == module_path(self.proof_root,
                                                                   mirror["module"], ".lean"),
                        "binding root source is not trusted")
                left = sha256(Path(mirror["rootSource"]))
                right = sha256(Path(mirror["source"]))
                require(left == right == mirror["rootSourceSha256"] == mirror["sha256"],
                        f"stale root/workspace source bytes: {mirror['module']}")
                origin = Path(mirror["artifact"])
                require(within(origin.resolve(),
                               (self.workspace / ".lake/build/lib/lean").resolve()),
                        f"genuine-query origin escapes W artifact root: {origin}")
            require(self.preparation.get("externalRootChanges") == [],
                    "undocumented root changes during preparation")
        self.environment_provenance = {
            "schema": ENVIRONMENT_SCHEMA,
            "manifest": str(self.path), "manifestSha256": self.manifest_sha256,
            "capturedLeanPathFile": str(self.captured_path_file),
            "capturedLeanPathFileSha256": capture["leanPathFileSha256"],
            "capturedLeanPath": self.captured_lean_path,
            "runtimeCapturedLeanPath": os.pathsep.join(self.runtime_captured_lean_path),
            "effectiveLeanPath": self.lean_path,
            "unifiedArtifactRoot": str(self.artifact_root),
            "leanExecutable": str(self.lean_executable),
            "leanExecutableSha256": toolchain["executableSha256"],
            "leanVersion": version, "sharedArtifactDigest": self.shared_digest,
            "workspace": str(self.workspace),
        }
        if validate:
            self.validate_shared()
            self.validate_columns()
            self.validate_unified()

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

    def validate_unified(self) -> None:
        for module, record in self.unified_bindings.items():
            artifact = Path(record["artifact"])
            bundle = artifact_bundle_binding(module, artifact, record.get("artifactBundle"))
            primary = next(item for item in bundle["files"]
                           if item["relativePath"] == artifact.name)
            require(primary["statSignature"] == record.get("copyStat") and
                    primary["sha256"] == record.get("artifactSha256"),
                    f"unified primary snapshot binding changed: {module}")
            source = SOURCES.read(Path(record["source"]),
                                  allow_inherited_heartbeats=record["kind"] == "genuine-query")
            require(source.sha256 == record["sourceSha256"],
                    f"unified source hash mismatch: {module}")
            origin_root = (self.workspace / ".lake/build/lib/lean").resolve() \
                if record["kind"] == "genuine-query" else \
                Path(self.column_data["legacyArtifactRoot"]).resolve()
            expected_base = module_path(origin_root, module).with_suffix("")
            for item in record["artifactBundle"]["files"]:
                origin = Path(item.get("originArtifact", ""))
                require(origin.parent == expected_base.parent and
                        origin.name == expected_base.name + "." +
                        item["relativePath"].split(".", 1)[1] and
                        item.get("originArtifactSha256") == item["sha256"],
                        f"companion origin escapes exact module base: {module}: {origin}")
                if record["kind"] == "prepared-column":
                    CONTENT.verify(origin, item["originArtifactSha256"])
            if record["kind"] == "genuine-query":
                workspace_source = Path(record["workspaceSource"])
                mirror_record = SOURCES.read(workspace_source, allow_inherited_heartbeats=True)
                require(mirror_record.sha256 == record["sourceSha256"],
                        f"unified W source hash mismatch: {module}")

    def external_bundle_ids(self, primary: dict[str, Any]) -> list[str]:
        path = Path(primary["path"])
        key = (str(path.parent), path.name.split(".", 1)[0])
        bundle = self.generic_exact_base.get(key, [])
        require(primary in bundle, f"external primary lacks exact-base bundle ledger: {path}")
        return sorted(record["id"] for record in bundle)

    def validate_external_ids(self, artifact_ids: Iterable[str]) -> None:
        for artifact_id in artifact_ids:
            record = self.generic_by_id.get(artifact_id)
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
        axiom = self.column_data.get("axiomEvidence")
        require(type(axiom) is dict and axiom and
                axiom.get("representativeReportCount") == 13,
                "missing validated producer axiom evidence")
        for path_key, sha_key in (("receipt", "receiptSha256"),
                                  ("source", "sourceSha256"), ("log", "logSha256")):
            path = Path(axiom[path_key])
            require(path.is_file() and sha256(path) == axiom[sha_key],
                    f"stale producer axiom {path_key}")
        requests = source_axiom_requests(Path(axiom["source"]))
        require(len(requests) == 13 and len(set(requests)) == 13,
                "producer axiom requests must contain 13 unique exact targets")
        require(audit_axiom_log(Path(axiom["source"]), Path(axiom["log"]),
                                expected_requests=requests) ==
                axiom.get("reports"), "producer axiom reports differ from pinned evidence")
        legacy_root = Path(self.column_data.get("legacyArtifactRoot", "")).resolve()
        require(legacy_root.is_absolute() and legacy_root != self.artifact_root,
                "invalid legacy prepared-column root")
        for module, record in self.column_bindings.items():
            source = Path(record["source"])
            artifact = Path(record["artifact"])
            require(within(source.resolve(), self.proof_root),
                    f"column source outside trusted root: {source}")
            require(within(artifact.resolve(), legacy_root),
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
        mirror = self.mirrors.get(module)
        if mirror is not None:
            # Frozen artifacts are detached from W oleans, never from W sources.
            # Both current source copies are mandatory and byte-identical.
            require(Path(mirror["rootSource"]) == project and project.is_file(),
                    f"missing/wrong trusted Root source for {module}")
            workspace_source = Path(mirror["source"])
            require(workspace_source == module_path(self.workspace / "proof", module, ".lean") and
                    workspace_source.is_file(),
                    f"missing/wrong W source for {module}")
            record = SOURCES.read(project, allow_inherited_heartbeats=True)
            workspace_record = SOURCES.read(workspace_source, allow_inherited_heartbeats=True)
            require(record.sha256 == workspace_record.sha256 == mirror["rootSourceSha256"] ==
                    mirror["sha256"],
                    f"unauthenticated inherited heartbeat/source change: {module}")
            return project, record, "trusted-root-and-W-source"
        require(project.is_file(), f"missing trusted project source for {module}")
        record = SOURCES.read(project)
        if module in self.column_bindings:
            require(record.sha256 == self.column_bindings[module]["sourceSha256"],
                    f"prepared column source mismatch: {module}")
        return project, record, "trusted-root"

    def register_generated_receipt(self, job: "Job", receipt: dict[str, Any]) -> None:
        require(job.kind == "lean" and receipt.get("fingerprint") == job.fingerprint,
                f"cannot register unbound generated receipt: {job.id}")
        binding = receipt.get("leanOutput", {}).get("finalBinding", {})
        path = Path(binding.get("path", ""))
        require(path == Path(job.output).resolve() and
                binding.get("namespace") == job.module and
                binding.get("sha256") == receipt.get("outputSha256", {}).get(str(path)),
                f"generated receipt output binding mismatch: {job.id}")
        final_bundle = receipt.get("leanOutput", {}).get("finalArtifactBundle", {})
        checked_bundle = artifact_bundle_binding(job.module, path, final_bundle,
                                                 require_complete_module_system=True)
        self.generated_bindings[job.module] = {
            "module": job.module, "artifact": str(path),
            "artifactSha256": binding["sha256"], "copyStat": binding["statSignature"],
            "artifactBundle": checked_bundle,
            "bindingId": "generated-dag", "receiptFingerprint": receipt["fingerprint"],
            "artifactSourceBinding": "executed-or-cached-valid-receipt",
        }

    def project_artifact(self, module: str) -> tuple[Path, dict[str, Any]]:
        record = self.unified_bindings.get(module) or self.generated_bindings.get(module)
        require(record is not None,
                f"project dependency lacks a unified frozen binding or valid generated-DAG output: {module}")
        path = Path(record["artifact"])
        require(path == module_path(self.artifact_root, module),
                f"wrong unified module/output binding: {module}")
        bundle = artifact_bundle_binding(module, path, record.get("artifactBundle"),
                                         require_complete_module_system=
                                         record.get("bindingId") == "generated-dag")
        primary = next(item for item in bundle["files"] if item["relativePath"] == path.name)
        require(primary["statSignature"] == record["copyStat"] and
                primary["sha256"] == record["artifactSha256"],
                f"unified/generated primary binding changed: {module}")
        return path, {**record, "artifactBundle": bundle,
                      "artifactBundleDigest": bundle["bundleDigest"], "bindingId": record.get("bindingId", "unified-overlay"),
                      "artifactSourceBinding": record.get(
                          "artifactSourceBinding", "frozen-origin-and-current-source")}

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
                "localMaxRecDepth": local_rec_depth_audit(source_record),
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
                    external.update(self.external_bundle_ids(generic))
            active.remove(name)

        visit(module, source, True)
        # Closure-time checks target the generic artifacts that this job actually
        # imports. Full-root validation already happened at Environment creation;
        # content cache uses ctime/inode/mode/size/mtime, not source mtime alone.
        self.validate_external_ids(sorted(external))
        result = {
            "schema": "elkies28-project-import-closure-v3-resource-audit",
            "targetModule": module, "targetOutput": str(output.resolve()),
            "sourceResourceSettings": {
                "reason": "fixed checked-in/generated kernel decide/norm_num certificate elaboration",
                "dynamicIncreaseAllowed": False,
                "cliHeartbeatOrRecDepthOverrideAllowed": False,
                "modules": {name: {"source": records[name]["source"],
                                   "sourceSha256": records[name]["sourceSha256"],
                                   "localMaxRecDepth": records[name]["localMaxRecDepth"]}
                            for name in sorted(records) if records[name]["localMaxRecDepth"]},
            },
            "modules": [records[name] for name in sorted(records)],
            "artifactBindings": {name: records[name]["artifactBinding"]
                                  for name in sorted(records) if "artifactBinding" in records[name]},
            "artifactBundleBindings": {name: records[name]["artifactBundle"]
                                        for name in sorted(records)
                                        if "artifactBundle" in records[name]},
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
    plan_hash: str
    environment: Environment
    batch_size: int = 0


def axiom_expectation(namespace: str, theorem: str) -> dict[str, Any]:
    require(MODULE_RE.fullmatch(namespace) is not None and
            MODULE_RE.fullmatch(theorem) is not None and "." not in theorem,
            f"invalid axiom expectation: {namespace}.{theorem}")
    return {"expectedSourceNamespace": namespace,
            "expectedAxiomRequests": [theorem],
            "expectedAxiomTargets": [f"{namespace}.{theorem}"]}


def batch_ranges(start: int, stop: int, batch_size: int) -> list[tuple[int, int]]:
    """Partition one already aligned leaf, including its exact partial tail."""
    require(type(batch_size) is int and batch_size > 0, "batch size must be positive")
    require(0 <= start < stop <= NON_SCALAR_ROWS, "invalid batch leaf interval")
    return [(cursor, min(cursor + batch_size, stop))
            for cursor in range(start, stop, batch_size)]


def batch_axiom_expectation(shard: str, start: int, stop: int) -> dict[str, Any]:
    """An ordered, exact expectation for every old FQ Row theorem in a Batch."""
    require(0 <= start < stop <= NON_SCALAR_ROWS, "invalid Batch axiom interval")
    namespaces = [f"Elkies28.NonScalar.GeneratedShards.{shard}.Row{row:05d}"
                  for row in range(start, stop)]
    requests = [f"row{row:05d}_ordinaryPi" for row in range(start, stop)]
    require(all(MODULE_RE.fullmatch(namespace) is not None for namespace in namespaces),
            "invalid Batch row namespace")
    return {"expectedSourceNamespaces": namespaces,
            "expectedAxiomRequests": requests,
            "expectedAxiomTargets": [f"{namespace}.{request}"
                                     for namespace, request in zip(namespaces, requests)]}


def make_batch_generation_job(identifier: str, leaf_start: int, leaf_stop: int,
                              start: int, stop: int, batch_size: int,
                              plan_path: Path, rows_dir: Path, private_dir: Path,
                              deps: list[str], environment: Environment,
                              tool_hashes: dict[str, str]) -> Job:
    """Construct a source-only internal action with no guessed plan digest."""
    shard = shard_name(leaf_start, leaf_stop)
    module = f"NonScalar.GeneratedShards.{shard}.Batch{start:06d}{stop:06d}"
    filename = f"Batch{start:06d}{stop:06d}.lean"
    canonical = module_path(environment.proof_root, module, ".lean")
    private_source, private_manifest = private_dir / filename, private_dir / batch_packer.MANIFEST_NAME
    row_sources = [rows_dir / f"Row{row:05d}.lean" for row in range(leaf_start, leaf_stop)]
    required_tools = (SCRIPTS / "shard_plan.py", SCRIPTS / "generate_shard_rows.py",
                      SCRIPTS / "check_shard_rows.py", BATCH_PACKER, BATCH_PUBLISHER,
                      BATCH_INDEPENDENT_CHECKER)
    require(all(str(path) in tool_hashes for path in required_tools),
            "Batch static pins do not cover planner/generator/checkers/publisher")
    data = {
        "leafStart": leaf_start, "leafStop": leaf_stop,
        "start": start, "stop": stop, "batchSize": batch_size,
        "planPath": str(plan_path), "rowsPath": str(rows_dir),
        "privateDirectory": str(private_dir),
        "privateBatchSource": str(private_source), "privateManifest": str(private_manifest),
        "canonicalSource": str(canonical), "batchModule": module,
        "rowGenerator": str(SCRIPTS / "generate_shard_rows.py"),
        "rowChecker": str(SCRIPTS / "check_shard_rows.py"),
        "batchGenerator": str(BATCH_PACKER), "publisher": str(BATCH_PUBLISHER),
        "independentChecker": str(BATCH_INDEPENDENT_CHECKER),
        "expectedGeneratorSha256": tool_hashes[str(SCRIPTS / "generate_shard_rows.py")],
        "expectedCheckerSha256": tool_hashes[str(SCRIPTS / "check_shard_rows.py")],
        "expectedBatchGeneratorSha256": tool_hashes[str(BATCH_PACKER)],
        "expectedPublisherSha256": tool_hashes[str(BATCH_PUBLISHER)],
        "expectedIndependentCheckerSha256": tool_hashes[str(BATCH_INDEPENDENT_CHECKER)],
        **batch_axiom_expectation(shard, start, stop),
    }
    runtime = sorted({str(plan_path), *(str(path) for path in row_sources),
                      *(str(path) for path in tool_hashes)})
    return Job(identifier, "internal", deps, 1, static_inputs=dict(tool_hashes),
               runtime_inputs=runtime,
               outputs=[str(private_source), str(private_manifest), str(canonical)],
               action="generate-batch", action_data=data)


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
              environment: Environment, lean_gib: int, batch_size: int = 0) -> Dag:
    require(0 <= start < stop <= NON_SCALAR_ROWS, "invalid requested interval")
    require(1 <= lean_gib <= RESERVATION_GIB, "invalid Lean reservation")
    require(type(batch_size) is int and batch_size >= 0, "batch size must be nonnegative")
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
    if batch_size:
        for path in (BATCH_PACKER, BATCH_PUBLISHER, BATCH_INDEPENDENT_CHECKER):
            tool_hashes[str(path)] = CONTENT.digest(path)
        require(tool_hashes[str(BATCH_PACKER)] == BATCH_PACKER_SHA256 ==
                batch_publisher.BATCH_GENERATOR_SHA256,
                "Batch packer differs from the committed generator pin")
        require(tool_hashes[str(BATCH_INDEPENDENT_CHECKER)] ==
                batch_publisher.INDEPENDENT_CHECKER_SHA256,
                "independent Batch checker differs from the publication pin")
    leaves = leaf_ranges(start, stop)
    generated_proof_root = environment.proof_root if batch_size else ROOT / "proof"
    leaf_finals: list[tuple[int, int, str]] = []
    for leaf_start, leaf_stop in leaves:
        shard = shard_name(leaf_start, leaf_stop)
        private = work_dir / "shards" / f"{leaf_start:06d}-{leaf_stop:06d}"
        plan_path = private / "source-plan.json"
        out_dir = generated_proof_root / "NonScalar/GeneratedShards" / shard
        rows_dir = (private / "standalone") if batch_size else out_dir
        prefix = f"leaf:{leaf_start}:{leaf_stop}"
        plan = external_job(prefix + ":plan", "python", [
            python, str(planner), "--start", str(leaf_start), "--stop", str(leaf_stop),
            "--output", str(plan_path)], [], dict(tool_hashes), [plan_path])
        add_job(jobs, fingerprints, plan, environment)
        generated_sources = [rows_dir / f"Row{row:05d}.lean"
                             for row in range(leaf_start, leaf_stop)] + [rows_dir / "Interval.lean"]
        generate = external_job(prefix + ":generate", "python", [
            python, str(generator), "--start", str(leaf_start), "--stop", str(leaf_stop),
            "--plan", str(plan_path), "--out", str(rows_dir)], [plan.id],
            {str(generator): tool_hashes[str(generator)]}, generated_sources)
        generate.runtime_inputs = [str(plan_path)]
        add_job(jobs, fingerprints, generate, environment)
        audit = external_job(prefix + ":audit", "python", [
            python, str(checker), "--plan", str(plan_path), "--shard", str(rows_dir),
            "--generator", str(generator)], [generate.id],
            {str(checker): tool_hashes[str(checker)]}, [])
        audit.runtime_inputs = [str(plan_path), *(str(path) for path in generated_sources)]
        add_job(jobs, fingerprints, audit, environment)
        interval_namespace = f"Elkies28.NonScalar.GeneratedShards.{shard}"
        interval_theorem = f"ordinaryPiOn_{leaf_start}_{leaf_stop}"
        if batch_size:
            batch_ids: list[str] = []
            batch_modules: list[str] = []
            batch_records: list[list[Any]] = []
            for batch_start, batch_stop in batch_ranges(leaf_start, leaf_stop, batch_size):
                batch_dir = work_dir / "batches" / shard / f"{batch_start:06d}-{batch_stop:06d}"
                packed = make_batch_generation_job(
                    f"batch-generate:{batch_start}:{batch_stop}", leaf_start, leaf_stop,
                    batch_start, batch_stop, batch_size, plan_path, rows_dir, batch_dir,
                    [audit.id], environment, tool_hashes)
                add_job(jobs, fingerprints, packed, environment)
                batch_module = packed.action_data["batchModule"]
                batch_job = lean_job(
                    f"batch:{batch_start}:{batch_stop}", batch_module,
                    Path(packed.action_data["canonicalSource"]), [packed.id, columns.id],
                    build_root, lean_gib,
                    static_inputs={str(BATCH_PACKER): tool_hashes[str(BATCH_PACKER)],
                                   str(BATCH_PUBLISHER): tool_hashes[str(BATCH_PUBLISHER)]},
                    action_data={"batchSize": batch_size,
                                 "batchInterval": [batch_start, batch_stop],
                                 "batchManifest": packed.action_data["privateManifest"],
                                 **batch_axiom_expectation(shard, batch_start, batch_stop)})
                add_job(jobs, fingerprints, batch_job, environment)
                batch_ids.append(batch_job.id)
                batch_modules.append(batch_module)
                batch_records.append([batch_start, batch_stop, batch_module])
            children = [(row, row + 1,
                         f"Elkies28.NonScalar.GeneratedShards.{shard}.Row{row:05d}."
                         f"row{row:05d}_ordinaryPi")
                        for row in range(leaf_start, leaf_stop)]
            interval = lean_job(prefix + ":interval",
                                f"NonScalar.GeneratedShards.{shard}.BatchInterval",
                                out_dir / "BatchInterval.lean", batch_ids,
                                build_root, lean_gib, action="render-aggregate",
                                action_data={"aggregateKind": "batch-interval",
                                             "start": leaf_start, "stop": leaf_stop,
                                             "children": children, "batches": batch_records,
                                             "imports": batch_modules,
                                             "namespace": interval_namespace,
                                             "theorem": interval_theorem,
                                             **axiom_expectation(interval_namespace, interval_theorem)})
        else:
            row_ids = []
            for row in range(leaf_start, leaf_stop):
                module = f"NonScalar.GeneratedShards.{shard}.Row{row:05d}"
                source = out_dir / f"Row{row:05d}.lean"
                theorem = f"row{row:05d}_ordinaryPi"
                row_job = lean_job(f"row:{row}", module, source, [audit.id, columns.id],
                                   build_root, lean_gib,
                                   action_data={"row": row,
                                                **axiom_expectation(f"Elkies28.{module}", theorem)})
                add_job(jobs, fingerprints, row_job, environment)
                row_ids.append(row_job.id)
            interval = lean_job(prefix + ":interval",
                                f"NonScalar.GeneratedShards.{shard}.Interval",
                                out_dir / "Interval.lean", row_ids, build_root, lean_gib,
                                action_data={"interval": [leaf_start, leaf_stop],
                                             **axiom_expectation(interval_namespace, interval_theorem)})
        add_job(jobs, fingerprints, interval, environment)
        qualified = f"{interval_namespace}.{interval_theorem}"
        leaf_finals.append((leaf_start, leaf_stop, qualified))
    children = leaf_finals
    child_ids = {f"{a}:{b}": f"leaf:{a}:{b}:interval" for a, b, _ in leaf_finals}
    aggregate_dir = generated_proof_root / "NonScalar/GeneratedAggregates"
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
                                        "imports": [jobs[dep].module for dep in deps],
                                        **axiom_expectation(namespace, theorem)})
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
                                    "imports": [jobs[dep].module for dep in deps],
                                    **axiom_expectation(namespace, theorem)})
        add_job(jobs, fingerprints, job, environment)
        children = [(a, b, f"{namespace}.{theorem}")]
        child_ids = {f"{a}:{b}": job.id}
    require(len(children) == 1 and children[0][0] == start and children[0][1] == stop,
            "final interval is not exact requested coverage")
    plan_hash = canonical_hash({identifier: {"fingerprint": job.fingerprint, "deps": job.deps}
                                for identifier, job in jobs.items()})
    final_id = child_ids[f"{start}:{stop}"]
    return Dag(jobs, final_id, children[0][2].rsplit(".", 1)[-1], leaves,
               column_hashes, plan_hash, environment, batch_size)


def render_aggregate(job: Job) -> str:
    data = job.action_data
    start, stop = data["start"], data["stop"]
    children = [tuple(child) for child in data["children"]]
    require(children and children[0][0] == start and children[-1][1] == stop,
            "aggregate child coverage mismatch")
    for left, right in zip(children, children[1:]):
        require(left[1] == right[0], "aggregate has a gap")
    batch_interval = data.get("aggregateKind") == "batch-interval"
    if batch_interval:
        batches = [tuple(batch) for batch in data.get("batches", [])]
        require(batches and data.get("imports") == [batch[2] for batch in batches],
                "BatchInterval imports must be exactly its ordered Batch modules")
        expected_children = []
        for batch_start, batch_stop, module in batches:
            shard = shard_name(start, stop)
            expected_module = (f"NonScalar.GeneratedShards.{shard}."
                               f"Batch{batch_start:06d}{batch_stop:06d}")
            require(module == expected_module, "BatchInterval has a foreign Batch import")
            expected_children.extend(
                (row, row + 1,
                 f"Elkies28.NonScalar.GeneratedShards.{shard}.Row{row:05d}."
                 f"row{row:05d}_ordinaryPi")
                for row in range(batch_start, batch_stop))
        require(children == expected_children,
                "BatchInterval children are not exact ordered singleton old FQ Row theorems")
        require(job.module == f"NonScalar.GeneratedShards.{shard}.BatchInterval",
                "wrong BatchInterval module identity")
    proof_children = children
    if batch_interval:
        # A packed Row theorem has type ordinaryPi (...) = 0, whereas the
        # balanced aggregate consumes OrdinaryPiOn intervals.  Adapt each
        # exact old-FQ row theorem explicitly; do not import covered Rows.
        proof_children = [
            (left, right,
             f"(ordinaryPiOn_singleton ⟨{left}, by decide⟩ {children[index][2]})")
            for index, (left, right, _) in enumerate(children)
        ]
    proof, final = balanced_terms(proof_children)
    # Both aggregate forms need the OrdinaryPiOn type and concatenation theorem;
    # Batch-only imports deliberately do not import covered Row modules.
    imports = ["NonScalar.OrdinaryPiOn", *data["imports"]]
    require(FORBIDDEN_IMPORT not in imports and all(name != FORBIDDEN_IMPORT for name in imports),
            "forbidden All import")
    require(not batch_interval or all(".Row" not in name for name in imports),
            "BatchInterval must never import an individual Row module")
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


def staged_lean_source(job: Job, environment: Environment) -> Path:
    """Lake requires the input below its own workspace root, even with LEAN_PATH.

    The authoritative bytes remain ROOT/proof.  Only a byte-bound private mirror
    is passed to Lake; the output still goes to the private build root.
    """
    require(job.is_lean and job.module, f"not a Lean module job: {job.id}")
    destination = module_path(environment.workspace / "proof", job.module, ".lean")
    require(within(destination, environment.workspace / "proof"),
            f"staged source escapes the private workspace: {destination}")
    require(destination.parent.resolve() == destination.parent.absolute(),
            f"symlinked staged source parent: {destination.parent}")
    require(not destination.is_symlink(), f"symlinked staged source: {destination}")
    return destination


def stage_lean_source(job: Job, environment: Environment) -> dict[str, Any]:
    """Atomically mirror a new strict source, never a divergent frozen mirror."""
    source = Path(job.source or "").resolve()
    require(source == module_path(environment.proof_root, job.module or "", ".lean").resolve(),
            f"noncanonical authoritative Lean input: {source}")
    record = SOURCES.read(source)  # New compilation targets never allow heartbeat options.
    payload = source.read_bytes()
    require(hashlib.sha256(payload).hexdigest() == record.sha256,
            f"source changed while staging: {source}")
    destination = staged_lean_source(job, environment)
    require(not destination.exists() or destination.is_file(),
            f"non-file staged source: {destination}")
    previous = sha256(destination) if destination.is_file() else None
    mirror = environment.mirrors.get(job.module or "")
    if mirror is not None:
        # A frozen generic source is evidence for an existing olean.  Replacing
        # it would invalidate that binding and could affect another consumer.
        require(Path(mirror["source"]).resolve() == destination.resolve() and
                previous == mirror["sha256"] == record.sha256,
                f"refusing to replace a frozen workspace source: {destination}")
    if previous != record.sha256:
        destination.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        temporary: Path | None = None
        try:
            with tempfile.NamedTemporaryFile(dir=destination.parent,
                                             prefix=destination.name + ".",
                                             suffix=".tmp", delete=False) as stream:
                temporary = Path(stream.name)
                stream.write(payload)
            require(sha256(temporary) == record.sha256,
                    f"staged source hash mismatch: {temporary}")
            os.replace(temporary, destination)
            temporary = None
        finally:
            if temporary is not None:
                temporary.unlink(missing_ok=True)
    require(destination.is_file() and not destination.is_symlink() and
            sha256(destination) == record.sha256 and sha256(source) == record.sha256,
            f"source staging verification failed: {source} -> {destination}")
    return {"authoritativeSource": str(source), "compiledSource": str(destination.resolve()),
            "sourceSha256": record.sha256, "compiledSourceSha256": record.sha256,
            "previousCompiledSourceSha256": previous}


def verify_staged_lean_source(job: Job, environment: Environment,
                              binding: dict[str, Any]) -> None:
    """Recheck both ends after Lean, including an attempted failed compilation."""
    source = Path(job.source or "").resolve()
    destination = staged_lean_source(job, environment)
    source_hash = sha256(source)
    destination_hash = sha256(destination)
    require(binding.get("authoritativeSource") == str(source) and
            binding.get("compiledSource") == str(destination.resolve()) and
            binding.get("sourceSha256") == source_hash and
            binding.get("compiledSourceSha256") == destination_hash and
            source_hash == destination_hash,
            f"compiled source binding changed: {job.id}")
    binding["postExecutionSourceSha256"] = source_hash
    binding["postExecutionCompiledSourceSha256"] = destination_hash


def prepare_lean(job: Job, environment: Environment) -> dict[str, Any]:
    require(job.is_lean and job.source and job.output and job.module,
            f"incomplete Lean job: {job.id}")
    require(job.module not in environment.unified_bindings,
            f"generated target would overwrite a frozen unified artifact: {job.module}")
    data = job.action_data
    requests, targets = data.get("expectedAxiomRequests"), data.get("expectedAxiomTargets")
    require(type(requests) is list and type(targets) is list and requests and targets and
            len(requests) == len(targets) and len(set(targets)) == len(targets) and
            all(type(item) is str and item for item in requests + targets),
            f"missing unique exact axiom targets: {job.id}")
    namespaces = data.get("expectedSourceNamespaces")
    if namespaces is not None:
        require(type(namespaces) is list and len(namespaces) == len(requests),
                f"Batch source namespace/axiom expectation length mismatch: {job.id}")
    closure = environment.closure(job.module, Path(job.source), Path(job.output))
    job.project_closure_digest = closure["closureDigest"]
    compute_fingerprint(job, environment)
    return closure


def source_axiom_requests(source: Path) -> list[str]:
    return AXIOM_COMMAND.findall(strip_lean_comments(source.read_text()))


def audit_axiom_log(source: Path, log: Path, *,
                    expected_targets: list[str] | tuple[str, ...] | None = None,
                    expected_requests: list[str] | tuple[str, ...] | None = None,
                    expected_namespace: str | list[str] | tuple[str, ...] | None = None) -> list[dict[str, Any]]:
    code = strip_lean_comments(source.read_text())
    requests = AXIOM_COMMAND.findall(code)
    namespaces = NAMESPACE_COMMAND.findall(code)
    if expected_requests is None:
        expected_requests = requests
    if expected_targets is None:
        namespace = namespaces[0] if len(namespaces) == 1 else ""
        expected_targets = [request if "." in request or not namespace
                            else f"{namespace}.{request}" for request in expected_requests]
    expected_requests = list(expected_requests)
    expected_targets = list(expected_targets)
    require(expected_targets and len(expected_targets) == len(expected_requests) and
            len(set(expected_targets)) == len(expected_targets),
            f"exact nonempty unique axiom targets required: {source}")
    require(requests == expected_requests,
            f"anchored #print axioms commands differ from expected requests: {source}: "
            f"{requests} != {expected_requests}")
    if expected_namespace is not None:
        if type(expected_namespace) is str:
            expected_namespaces = [expected_namespace] if expected_namespace else []
        else:
            require(type(expected_namespace) in (list, tuple) and
                    all(type(name) is str for name in expected_namespace),
                    "invalid expected source namespace list")
            expected_namespaces = list(expected_namespace)
        require(namespaces == expected_namespaces,
                f"source namespace differs from axiom target binding: {namespaces} != "
                f"{expected_namespaces}")
    text = log.read_text()
    events: list[tuple[int, str, list[str]]] = []
    for match in AXIOM_DEPENDS.finditer(text):
        name = match.group(1).strip("'")
        axioms = [token.strip() for token in match.group(2).split(",") if token.strip()]
        require(set(axioms) <= STANDARD_AXIOMS, f"forbidden axioms for {name}: {axioms}")
        events.append((match.start(), name, axioms))
    for match in AXIOM_INDEPENDENT.finditer(text):
        events.append((match.start(), match.group(1).strip("'"), []))
    events.sort(key=lambda event: event[0])
    actual_targets = [name for _, name, _ in events]
    require(actual_targets == expected_targets,
            f"fully-qualified axiom reports must be exact, ordered, nonempty, and unique: "
            f"{actual_targets} != {expected_targets}")
    return [{"theorem": request, "leanName": target, "axioms": axioms}
            for request, target, (_, _, axioms) in zip(expected_requests, expected_targets, events)]


PUBLICATION_BINDING_KEYS = (
    "schema", "canonicalPath", "rootRelativePath", "module", "coverage",
    "batchSha256", "manifestSha256", "sourceAfterSha256", "privateBatchPath",
    "privateManifestPath", "proofBoundary", "sourceBindingDigest",
    "batchGeneratorSha256", "sourcePlanSha256", "rowGeneratorSha256",
    "rowCheckerSha256", "independentAudit", "artifactPolicy",
)


def validated_batch_action(job: Job, environment: Environment) -> dict[str, Any]:
    require(job.kind == "internal" and job.action == "generate-batch",
            f"not a generate-batch action: {job.id}")
    data = job.action_data
    integer_keys = ("leafStart", "leafStop", "start", "stop", "batchSize")
    require(all(type(data.get(key)) is int for key in integer_keys),
            f"non-integer Batch action data: {job.id}")
    leaf_start, leaf_stop = data["leafStart"], data["leafStop"]
    start, stop, batch_size = data["start"], data["stop"], data["batchSize"]
    require(0 <= leaf_start <= start < stop <= leaf_stop <= NON_SCALAR_ROWS and
            batch_size > 0 and (start - leaf_start) % batch_size == 0 and
            stop == min(start + batch_size, leaf_stop),
            f"Batch action has gap/overlap or partial-tail mismatch: {job.id}")
    shard = shard_name(leaf_start, leaf_stop)
    module = f"NonScalar.GeneratedShards.{shard}.Batch{start:06d}{stop:06d}"
    filename = f"Batch{start:06d}{stop:06d}.lean"
    canonical = module_path(environment.proof_root, module, ".lean")
    private = Path(data.get("privateDirectory", ""))
    private_source, private_manifest = private / filename, private / batch_packer.MANIFEST_NAME
    require(private.is_absolute() and not within(private.resolve(), environment.proof_root) and
            data.get("batchModule") == module and
            Path(data.get("canonicalSource", "")) == canonical and
            Path(data.get("privateBatchSource", "")) == private_source and
            Path(data.get("privateManifest", "")) == private_manifest and
            job.outputs == [str(private_source), str(private_manifest), str(canonical)],
            f"Batch module/source/output identity mismatch: {job.id}")
    expected_axioms = batch_axiom_expectation(shard, start, stop)
    require(all(data.get(key) == value for key, value in expected_axioms.items()),
            f"Batch generation FQ axiom expectation mismatch: {job.id}")
    plan, rows = Path(data.get("planPath", "")), Path(data.get("rowsPath", ""))
    require(plan.is_absolute() and rows.is_absolute(),
            f"Batch plan/rows paths must be absolute: {job.id}")
    tools = {
        "rowGenerator": "expectedGeneratorSha256",
        "rowChecker": "expectedCheckerSha256",
        "batchGenerator": "expectedBatchGeneratorSha256",
        "publisher": "expectedPublisherSha256",
        "independentChecker": "expectedIndependentCheckerSha256",
    }
    exact_tool_paths = {
        "rowGenerator": SCRIPTS / "generate_shard_rows.py",
        "rowChecker": SCRIPTS / "check_shard_rows.py",
        "batchGenerator": BATCH_PACKER,
        "publisher": BATCH_PUBLISHER,
        "independentChecker": BATCH_INDEPENDENT_CHECKER,
    }
    for path_key, sha_key in tools.items():
        path = Path(data.get(path_key, ""))
        require(path.is_absolute() and path == exact_tool_paths[path_key],
                f"unexpected Batch tool identity: {path_key}: {path}")
        require(HEX64_RE.fullmatch(str(data.get(sha_key, ""))) is not None,
                f"invalid Batch tool pin: {sha_key}")
    expected_runtime = {str(plan), *(str(rows / f"Row{row:05d}.lean")
                                     for row in range(leaf_start, leaf_stop))}
    require(expected_runtime <= set(job.runtime_inputs) and
            {data[key] for key in tools} <= set(job.runtime_inputs),
            f"Batch runtime inputs omit plan/Row/tool sources: {job.id}")
    return {"data": data, "plan": plan, "rows": rows, "private": private,
            "privateSource": private_source, "privateManifest": private_manifest,
            "canonical": canonical, "module": module, "tools": tools}


def render_batch_for_job(job: Job, environment: Environment) -> dict[str, Any]:
    """Compute the post-dependency plan hash and rerender entirely in memory."""
    checked = validated_batch_action(job, environment)
    data = checked["data"]
    plan_sha = CONTENT.digest(checked["plan"])
    for path_key, sha_key in checked["tools"].items():
        CONTENT.verify(Path(data[path_key]), data[sha_key])
    batch, manifest_bytes, metadata = batch_packer.render(
        checked["plan"], checked["rows"], checked["private"], data["start"], data["stop"],
        Path(data["rowGenerator"]), Path(data["rowChecker"]), plan_sha,
        data["expectedGeneratorSha256"], data["expectedCheckerSha256"])
    manifest = metadata["manifest"]
    require(manifest.get("schema") == batch_packer.SCHEMA and
            manifest.get("coverage", {}).get("rowNumbers") ==
            list(range(data["start"], data["stop"])) and
            manifest.get("batch", {}).get("module") == checked["module"] and
            manifest.get("batch", {}).get("path") == checked["privateSource"].name and
            [row.get("ordinaryPi", {}).get("fqName") for row in manifest.get("rows", [])] ==
            data["expectedAxiomTargets"],
            f"packer returned wrong Batch coverage/module/FQ theorem ledger: {job.id}")
    require(manifest["batch"]["sha256"] == hashlib.sha256(batch).hexdigest() and
            manifest_bytes == batch_packer.canonical_json(manifest),
            f"packer returned inconsistent Batch bytes/manifest: {job.id}")
    return {**checked, "batch": batch, "manifestBytes": manifest_bytes,
            "metadata": metadata, "manifest": manifest, "planSha256": plan_sha}


def publication_binding(receipt: dict[str, Any]) -> dict[str, Any]:
    require(type(receipt) is dict, "Batch publication receipt must be an object")
    return {key: receipt[key] for key in PUBLICATION_BINDING_KEYS}


def batch_generation_record(rendered: dict[str, Any], publication: dict[str, Any]) -> dict[str, Any]:
    manifest = rendered["manifest"]
    return {
        "schema": "elkies28-non-scalar-batch-generation-receipt-v1",
        "batchModule": rendered["module"],
        "canonicalSource": str(rendered["canonical"]),
        "privateBatchSource": str(rendered["privateSource"]),
        "privateManifest": str(rendered["privateManifest"]),
        "coverage": manifest["coverage"],
        "expectedAxiomTargets": rendered["data"]["expectedAxiomTargets"],
        "sourcePlanSha256": rendered["planSha256"],
        "batchSourceSha256": hashlib.sha256(rendered["batch"]).hexdigest(),
        "batchManifestSha256": hashlib.sha256(rendered["manifestBytes"]).hexdigest(),
        "rowGeneratorSha256": manifest["bindings"]["rowGenerator"]["sha256"],
        "rowCheckerSha256": manifest["bindings"]["rowChecker"]["sha256"],
        "batchGeneratorSha256": manifest["bindings"]["batchGenerator"]["sha256"],
        "publisherSha256": rendered["data"]["expectedPublisherSha256"],
        "independentCheckerSha256": rendered["data"]["expectedIndependentCheckerSha256"],
        "publication": publication,
        "publicationBinding": publication_binding(publication),
    }


def generate_batch(job: Job, environment: Environment,
                   production_lock: ProductionLock | None) -> dict[str, Any]:
    require(production_lock is not None,
            f"generate-batch requires the entered production lock: {job.id}")
    rendered = render_batch_for_job(job, environment)
    batch_packer.write_outputs(rendered["batch"], rendered["manifestBytes"],
                               rendered["metadata"])
    data = rendered["data"]
    with batch_publisher.driver_lock_token(production_lock, root=environment.root) as token:
        publication = batch_publisher.publish_batch(
            rendered["private"], token, root=environment.root,
            independent_checker=Path(data["independentChecker"]),
            independent_checker_sha256=data["expectedIndependentCheckerSha256"],
            checker_timeout=BATCH_CHECKER_TIMEOUT)
    require(rendered["canonical"].read_bytes() == rendered["batch"] and
            rendered["privateSource"].read_bytes() == rendered["batch"] and
            rendered["privateManifest"].read_bytes() == rendered["manifestBytes"],
            f"published Batch source/private pair differs from rendering: {job.id}")
    return batch_generation_record(rendered, publication)


def validate_cached_batch(job: Job, receipt: dict[str, Any], environment: Environment,
                          production_lock: ProductionLock | None) -> None:
    """Cached source acceptance reruns both renderers and validates Root bytes."""
    rendered = render_batch_for_job(job, environment)
    failures = batch_packer.output_failures(
        rendered["batch"], rendered["manifestBytes"], rendered["metadata"], for_check=True)
    require(not failures, f"cached private Batch rerender mismatch: {failures}")
    stored = receipt.get("batchGeneration")
    require(type(stored) is dict and type(stored.get("publicationBinding")) is dict and
            type(stored.get("publication")) is dict,
            f"cached Batch lacks source-publication binding: {job.id}")
    require(publication_binding(stored["publication"]) == stored["publicationBinding"],
            f"cached Batch publication receipt/binding disagree: {job.id}")
    require(production_lock is not None,
            f"cached Batch validation requires the entered production lock: {job.id}")
    data = rendered["data"]
    with batch_publisher.driver_lock_token(production_lock, root=environment.root) as token:
        publication = batch_publisher.validate_published_batch(
            rendered["private"], token, root=environment.root,
            expected_binding=stored["publicationBinding"],
            independent_checker=Path(data["independentChecker"]),
            independent_checker_sha256=data["expectedIndependentCheckerSha256"],
            checker_timeout=BATCH_CHECKER_TIMEOUT)
    expected = batch_generation_record(rendered, publication)
    for key, value in expected.items():
        if key != "publication":  # before/state/created legitimately change on replay
            require(stored.get(key) == value, f"cached Batch generation receipt mismatch: {key}")


def valid_receipt(job: Job, path: Path, environment: Environment,
                  work_dir: Path, dependency_fingerprints: dict[str, str],
                  production_lock: ProductionLock | None = None) -> dict[str, Any] | None:
    if not path.is_file():
        return None
    try:
        job.dependency_fingerprints = dependency_fingerprints
        closure = prepare_lean(job, environment) if job.is_lean else None
        # prepare_lean has already bound closureSha256 and recomputed the job
        # fingerprint; doing it here again cannot add a filesystem check.
        receipt = load_json(path)
        if (receipt.get("schema") != RECEIPT_SCHEMA or
                receipt.get("driverSha256") != DRIVER_SHA256 or receipt.get("id") != job.id or
                receipt.get("fingerprint") != job.fingerprint or
                receipt.get("returnCode") != 0 or receipt.get("processReturnCode") != 0 or
                receipt.get("timedOut") is not False or
                receipt.get("status") != "rc0" or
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
                (not job.is_lean and set(receipt.get("outputSha256", {})) != set(job.outputs)):
            return None
        if job.is_lean:
            log = Path(receipt["log"])
            if (receipt.get("projectClosureDigest") != closure["closureDigest"] or
                    receipt.get("sourceResourceSettings") != closure["sourceResourceSettings"] or
                    not log.is_file() or CONTENT.digest(log) != receipt.get("logSha256") or
                    not receipt.get("axiomAuditPassed")):
                return None
            persisted = Path(receipt["projectClosureRecord"])
            if not persisted.is_file() or load_json(persisted) != closure:
                return None
            if audit_job_axioms(job, log) != receipt.get("axiomReports"):
                return None
            staging = receipt.get("leanSourceStaging")
            if type(staging) is not dict:
                return None
            source = Path(job.source or "").resolve()
            staged = staged_lean_source(job, environment)
            expected_hash = SOURCES.read(source).sha256
            if (staging.get("authoritativeSource") != str(source) or
                    staging.get("compiledSource") != str(staged.resolve()) or
                    any(staging.get(key) != expected_hash for key in (
                        "sourceSha256", "compiledSourceSha256",
                        "postExecutionSourceSha256", "postExecutionCompiledSourceSha256")) or
                    not staged.is_file() or staged.is_symlink() or
                    CONTENT.digest(staged) != expected_hash):
                return None
            previous = staging.get("previousCompiledSourceSha256")
            if previous is not None and re.fullmatch(r"[0-9a-f]{64}", str(previous)) is None:
                return None
            core = receipt.get("core")
            if type(core) is not int or receipt.get("command") != exact_lean_command(job, core, environment):
                return None
            if receipt.get("resourcePolicy") != lean_resource_policy(job, core, environment):
                return None
            lean_output = receipt.get("leanOutput")
            if type(lean_output) is not dict:
                return None
            temporary = lean_temp_output(job)
            final = Path(job.output or "").resolve()
            final_binding = lean_output.get("finalBinding")
            temporary_binding = lean_output.get("temporaryBinding")
            final_bundle = lean_output.get("finalArtifactBundle")
            temporary_bundle = lean_output.get("temporaryArtifactBundle")
            if (lean_output.get("temporaryOutput") != str(temporary) or
                    lean_output.get("finalOutput") != str(final) or
                    lean_temp_directory(job).exists() or type(final_binding) is not dict or
                    type(temporary_binding) is not dict or type(final_bundle) is not dict or
                    type(temporary_bundle) is not dict or
                    temporary_binding.get("path") != str(temporary) or
                    temporary_binding.get("namespace") != job.module or
                    final_bundle != artifact_bundle_binding(
                        job.module or "", final, require_complete_module_system=True)):
                return None
            try:
                final_primary = next(item for item in final_bundle["files"]
                                     if Path(item["path"]) == final)
                temporary_primary = next(item for item in temporary_bundle["files"]
                                         if Path(item["path"]) == temporary)
            except (StopIteration, KeyError, TypeError):
                return None
            temporary_projection = [{"relativePath": item.get("relativePath"),
                                     "sha256": item.get("sha256"),
                                     "sizeBytes": item.get("sizeBytes")}
                                    for item in temporary_bundle.get("files", [])]
            final_projection = [{"relativePath": item.get("relativePath"),
                                 "sha256": item.get("sha256"),
                                 "sizeBytes": item.get("sizeBytes")}
                                for item in final_bundle.get("files", [])]
            expected_temporary_binding = {key: value for key, value in temporary_primary.items()
                                          if key != "relativePath"}
            expected_final_binding = {key: value for key, value in final_primary.items()
                                      if key != "relativePath"}
            if (temporary_projection != final_projection or
                    temporary_binding != expected_temporary_binding or
                    final_binding != expected_final_binding or
                    temporary_bundle.get("primarySha256") != final_bundle.get("primarySha256") or
                    final_bundle.get("primary") != str(final) or
                    temporary_bundle.get("primary") != str(temporary) or
                    final_binding.get("sha256") != receipt.get("artifactSha256") or
                    final_binding.get("sha256") != receipt.get("outputSha256", {}).get(str(final)) or
                    set(receipt.get("outputSha256", {})) !=
                    {item["path"] for item in final_bundle["files"]}):
                return None
            environment.register_generated_receipt(job, receipt)
        elif job.action == "generate-batch":
            validate_cached_batch(job, receipt, environment, production_lock)
        return receipt
    except (OSError, ValueError, KeyError, TypeError, RuntimeError, json.JSONDecodeError):
        return None


def lean_temp_directory(job: Job) -> Path:
    require(job.is_lean and job.output and job.module, f"not a Lean output job: {job.id}")
    final = Path(job.output).resolve()
    relative = Path(job.module.replace(".", "/") + ".olean")
    artifact_root = final
    for _ in relative.parts:
        artifact_root = artifact_root.parent
    require(final == artifact_root / relative, f"wrong final module output path: {final}")
    token = canonical_hash({"id": job.id, "module": job.module, "output": str(final)})[:20]
    return artifact_root / ".non-scalar-part" / token


def lean_temp_output(job: Job) -> Path:
    require(job.module, f"missing Lean module: {job.id}")
    relative = Path(job.module.replace(".", "/") + ".olean")
    return lean_temp_directory(job) / relative


def publish_lean_bundle(job: Job) -> dict[str, Any]:
    """Publish companions first and primary last; never bless a lone .olean rename."""
    temporary = lean_temp_output(job)
    temporary_bundle = artifact_bundle_binding(job.module or "", temporary,
                                                require_complete_module_system=True)
    final = Path(job.output or "").resolve()
    require(final.name == temporary.name and final.is_absolute(),
            f"wrong final Lean primary output: {final}")
    final.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    expected_names = {item["relativePath"] for item in temporary_bundle["files"]}
    base_name = final.with_suffix("").name
    for existing in final.parent.iterdir():
        if existing.name.startswith(base_name + ".") and existing.name not in expected_names:
            require(not existing.is_symlink() and existing.is_file(),
                    f"unsafe stale generated bundle member: {existing}")
            existing.unlink()
    ordered = [item for item in temporary_bundle["files"]
               if item["relativePath"] != temporary.name]
    ordered += [item for item in temporary_bundle["files"]
                if item["relativePath"] == temporary.name]
    for item in ordered:
        source = Path(item["path"])
        os.replace(source, final.parent / source.name)
    final_bundle = artifact_bundle_binding(job.module or "", final,
                                            require_complete_module_system=True)
    expected_bytes = [{"relativePath": item["relativePath"], "sha256": item["sha256"],
                       "sizeBytes": item["sizeBytes"]} for item in temporary_bundle["files"]]
    actual_bytes = [{"relativePath": item["relativePath"], "sha256": item["sha256"],
                     "sizeBytes": item["sizeBytes"]} for item in final_bundle["files"]]
    require(actual_bytes == expected_bytes, f"published bundle differs from temporary bundle: {job.id}")
    tree = lean_temp_directory(job)
    if tree.exists():
        shutil.rmtree(tree)
    return final_bundle


def audit_job_axioms(job: Job, log: Path) -> list[dict[str, Any]]:
    data = job.action_data
    namespaces = data.get("expectedSourceNamespaces",
                          data.get("expectedSourceNamespace", ""))
    return audit_axiom_log(Path(job.source or ""), log,
                           expected_targets=data.get("expectedAxiomTargets"),
                           expected_requests=data.get("expectedAxiomRequests"),
                           expected_namespace=namespaces)


def exact_lean_command(job: Job, core: int, environment: Environment) -> list[str]:
    require(job.source and job.output and job.project_closure_digest,
            f"unprepared Lean job: {job.id}")
    staged = staged_lean_source(job, environment)
    require(staged.is_file() and not staged.is_symlink() and
            CONTENT.digest(staged) == SOURCES.read(Path(job.source)).sha256,
            f"missing or stale byte-bound staged source: {staged}")
    temporary = lean_temp_output(job)
    require(within(temporary, lean_temp_directory(job)) and
            within(temporary, environment.artifact_root) and
            temporary == lean_temp_directory(job) /
            Path((job.module or "").replace(".", "/") + ".olean"),
            f"Lean temporary output escapes its unique unified-root subtree: {temporary}")
    return ["/usr/bin/taskset", "-c", str(core), str(environment.lean_executable), "-T1",
            "-o", str(temporary), str(staged.resolve())]


def lean_resource_policy(job: Job, core: int, environment: Environment) -> dict[str, Any]:
    command = exact_lean_command(job, core, environment)
    # prepare_lean/source_for already rejected every source-level heartbeat option.
    single_cpu = (type(core) is int and command[:2] == ["/usr/bin/taskset", "-c"] and
                  command[2] == str(core) and command[3] == str(environment.lean_executable))
    return {
        "mode": "newly-compiled-default-heartbeat",
        "sourceAndCommandHaveNoHeartbeatOverride": True,
        "defaultHeartbeat": True,
        "singleCoreVerified": bool(single_cpu and "-T1" in command),
        "dashT1Present": "-T1" in command,
        "tasksetSingleCpuVerified": single_cpu,
        "ownerThreadLimit": "LEAN_NUM_THREADS=1",
    }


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
            temporary_tree = lean_temp_directory(job)
            require(temporary_tree.parent == self.environment.artifact_root / ".non-scalar-part" and
                    within(temporary_tree, self.environment.artifact_root),
                    f"unsafe temporary tree: {temporary_tree}")
            if temporary_tree.exists():
                require(temporary_tree.is_dir() and not temporary_tree.is_symlink(),
                        f"temporary tree is not a real directory: {temporary_tree}")
                shutil.rmtree(temporary_tree)
            lean_temp_output(job).parent.mkdir(mode=0o700, parents=True, exist_ok=True)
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
        temporary_binding = None
        temporary_bundle = None
        if job.is_lean and return_code == 0:
            temporary = lean_temp_output(job)
            temporary_bundle = artifact_bundle_binding(job.module or "", temporary,
                                                        require_complete_module_system=True)
            temporary_binding = {key: value for key, value in next(
                item for item in temporary_bundle["files"] if Path(item["path"]) == temporary
            ).items() if key != "relativePath"}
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
            axiom_reports = audit_job_axioms(job, log)
        return {"returnCode": return_code, "processReturnCode": process_return_code,
                "elapsedSeconds": elapsed, "maxRssKiB": rss, "timedOut": timed_out,
                "timeoutSeconds": self.timeout, "processGroupKilled": group_killed,
                "command": command, "leanPath": child_env["LEAN_PATH"],
                "assignedCore": core,
                "processGroupCpuSeconds": group_cpu,
                "processGroupAverageCores": group_cpu / elapsed if group_cpu is not None and elapsed > 0 else None,
                "schedulerChildrenCpuDeltaSeconds": max(0.0, scheduler_cpu_delta),
                "processGroupAccounting": "/usr/bin/time user+system CPU seconds for this command/descendant tree; maximum RSS is its per-process maximum. schedulerChildrenCpuDeltaSeconds is process-wide across concurrent workers and is diagnostic only.",
                "axiomReports": axiom_reports,
                "temporaryOutputBinding": temporary_binding,
                "temporaryArtifactBundle": temporary_bundle}


def materialize(job: Job, environment: Environment,
                production_lock: ProductionLock | None = None) -> dict[str, Any] | None:
    if job.action == "render-aggregate":
        target = Path(job.source or "")
        if target.exists():
            before_stat = target.stat()
            before = sha256(target)
            require(read_stat_stable(before_stat, target.stat()) and sha256(target) == before,
                    f"aggregate source concurrently modified: {target}")
        target.parent.mkdir(parents=True, exist_ok=True)
        temporary = target.with_suffix(".tmp")
        temporary.write_text(render_aggregate(job))
        os.replace(temporary, target)
    elif job.action == "generate-batch":
        return generate_batch(job, environment, production_lock)
    elif job.action == "prepared-columns":
        environment.validate_columns()
        atomic_json(Path(job.outputs[0]), {
            "schema": "elkies28-prepared-columns-v1", "count": COLUMN_COUNT + 1,
            "bindingDigest": environment.column_digest,
            "producerFinalReportSha256": environment.column_data.get("finalReportSha256"),
            "environmentManifestSha256": environment.manifest_sha256})


def execute_and_receipt(job: Job, core: int | None, work_dir: Path,
                        runner: Runner, environment: Environment,
                        dependency_fingerprints: dict[str, str],
                        production_lock: ProductionLock | None = None) -> dict[str, Any]:
    started = time.monotonic()
    log = work_dir / "logs" / (Path(receipt_path(work_dir, job)).stem + ".log")
    result: dict[str, Any] = {}
    before: dict[str, Any] | None = None
    runtime_hashes: dict[str, str] = {}
    output_hashes: dict[str, str] = {}
    static_hashes: dict[str, str] = {}
    axiom_reports = None
    closure_path = None
    lean_staging: dict[str, Any] | None = None
    temporary_binding: dict[str, Any] | None = None
    final_binding: dict[str, Any] | None = None
    temporary_bundle: dict[str, Any] | None = None
    final_bundle: dict[str, Any] | None = None
    temporary = lean_temp_output(job) if job.is_lean else None
    try:
        job.dependency_fingerprints = dependency_fingerprints
        static_hashes = current_hashes(job.static_inputs, job.static_inputs)
        action_result = materialize(job, environment, production_lock)
        if job.is_lean:
            require(job.output is not None, "missing private Lean output")
            Path(job.output).parent.mkdir(parents=True, exist_ok=True)
            before = prepare_lean(job, environment)
            closure_path = environment.persist_closure(work_dir, before)
            lean_staging = stage_lean_source(job, environment)
        else:
            compute_fingerprint(job, environment)
        runtime_hashes = current_hashes(job.runtime_inputs)
        if job.kind == "internal":
            require(job.action in {"prepared-columns", "generate-batch"},
                    f"unknown internal action: {job.action}")
            result = {"returnCode": 0, "processReturnCode": 0,
                      "command": [], "action": job.action,
                      "batchGeneration": action_result}
        else:
            try:
                result = runner(job, core, log)
            finally:
                if lean_staging is not None:
                    verify_staged_lean_source(job, environment, lean_staging)
        return_code = int(result.get("returnCode", 1))
        if job.is_lean:
            if return_code == 0:
                temporary_binding = result.get("temporaryOutputBinding")
                temporary_bundle = result.get("temporaryArtifactBundle")
                current_temporary_bundle = artifact_bundle_binding(
                    job.module or "", temporary, require_complete_module_system=True)
                require(temporary_bundle == current_temporary_bundle and
                        type(temporary_binding) is dict and temporary_binding == {
                            key: value for key, value in next(
                                item for item in current_temporary_bundle["files"]
                                if Path(item["path"]) == temporary
                            ).items() if key != "relativePath"},
                        f"temporary Lean bundle changed immediately after run: {job.id}")
            after = environment.closure(job.module or "", Path(job.source or ""),
                                        Path(job.output or ""))
            require(after["closureDigest"] == (before or {})["closureDigest"],
                    f"project source/import artifact changed while executing {job.id}")
            if return_code == 0:
                require(temporary_bundle == artifact_bundle_binding(
                    job.module or "", temporary, require_complete_module_system=True),
                    f"temporary Lean bundle changed after closure: {job.id}")
                axiom_reports = audit_job_axioms(job, log)
                require(axiom_reports == result.get("axiomReports"),
                        f"Lean axiom report changed during execution: {job.id}")
                final_bundle = publish_lean_bundle(job)
                final_binding = {key: value for key, value in next(
                    item for item in final_bundle["files"]
                    if Path(item["path"]) == Path(job.output or "").resolve()
                ).items() if key != "relativePath"}
                require(final_binding["path"] == str(Path(job.output or "").resolve()),
                        f"wrong final Lean output path: {job.id}")
        runtime_hashes = current_hashes(job.runtime_inputs)
        static_hashes = current_hashes(job.static_inputs, job.static_inputs)
        output_hashes = current_hashes(job.outputs)
        if final_bundle is not None:
            output_hashes = {item["path"]: item["sha256"] for item in final_bundle["files"]}
        if return_code == 0 and job.is_lean:
            require(axiom_reports is not None and final_binding is not None and
                    final_bundle is not None,
                    f"Lean RC0 without axiom/final-bundle evidence: {job.id}")
            require(final_bundle == artifact_bundle_binding(
                job.module or "", Path(job.output or ""), require_complete_module_system=True),
                    f"final Lean bundle changed before receipt publication: {job.id}")
        status = "rc0" if return_code == 0 else "failed"
    except Exception as error:
        if temporary is not None:
            tree = lean_temp_directory(job)
            if tree.exists() and tree.is_dir() and not tree.is_symlink():
                shutil.rmtree(tree)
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
        "axiomAuditPassed": bool(job.is_lean and axiom_reports and final_binding and final_bundle),
        "axiomReports": axiom_reports, "allowedAxioms": sorted(STANDARD_AXIOMS),
        "batchGeneration": result.get("batchGeneration"),
        "environment": environment.environment_provenance,
        "projectClosureDigest": job.project_closure_digest,
        "projectClosureRecord": str(closure_path) if closure_path else None,
        "sourceResourceSettings": before.get("sourceResourceSettings") if before else None,
        "projectModuleCount": len(before["modules"]) if before else None,
        "externalArtifactIdCount": len(before["externalArtifactIds"]) if before else None,
        "leanSourceStaging": lean_staging,
        "leanOutput": {"temporaryOutput": str(temporary) if temporary else None,
                       "temporaryBinding": temporary_binding,
                       "temporaryArtifactBundle": temporary_bundle,
                       "finalOutput": str(Path(job.output).resolve()) if job.output else None,
                       "finalBinding": final_binding,
                       "finalArtifactBundle": final_bundle},
        "reserveGiB": job.reserve_gib, "core": core,
        "resourcePolicy": (lean_resource_policy(job, core, environment)
                           if job.is_lean and status == "rc0" and type(core) is int else None),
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
    if job.is_lean:
        environment.register_generated_receipt(job, receipt)
    return receipt


class Scheduler:
    def __init__(self, dag: Dag, work_dir: Path, max_workers: int,
                 lean_gib: int, job_budget: int, runner: Runner,
                 cpu_ids: list[int] | None = None,
                 production_lock: ProductionLock | None = None,
                 python_workers: int = DEFAULT_PYTHON_WORKERS):
        require(1 <= max_workers, "max-workers must be positive")
        require(1 <= python_workers <= MAX_PYTHON_WORKERS,
                f"python-workers must be within 1..{MAX_PYTHON_WORKERS}")
        require(0 <= job_budget, "jobs budget must be nonnegative")
        require(1 <= lean_gib <= RESERVATION_GIB, "oversize Lean reservation")
        self.dag, self.work_dir, self.runner = dag, work_dir, runner
        self.production_lock = production_lock
        self.max_workers = min(max_workers, 3)
        self.python_workers = python_workers
        self.max_total_workers = self.max_workers + self.python_workers
        self.lean_gib = lean_gib
        self.job_budget = job_budget
        # Always leave one Python reservation available, even when every Lean
        # slot is occupied. Non-Lean jobs still use their actual 1 GiB reserves
        # and may therefore reach fewer than python_workers concurrent jobs.
        self.cpu_count = min(self.max_workers, 3,
                             (RESERVATION_GIB - PYTHON_HEADROOM_GIB) // lean_gib,
                             len(cpu_ids or []))
        require(self.cpu_count >= 1,
                "no Lean job fits reservation with Python headroom or has a pinned CPU")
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
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.max_total_workers) as pool:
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
                                                   self.dag.environment, self.work_dir, deps,
                                                   self.production_lock)
                    if cached_receipt is not None:
                        succeeded[identifier] = cached_receipt
                        pending.remove(identifier)
                        cached += 1
                        progressed = True
                        continue
                    if failure or executed >= self.job_budget or len(running) >= self.max_total_workers:
                        continue
                    if used_gib + job.reserve_gib > RESERVATION_GIB:
                        continue
                    lean_running = sum(value[0].is_lean for value in running.values())
                    core = None
                    if job.is_lean:
                        if lean_running >= self.cpu_count:
                            continue
                        occupied = {value[1] for value in running.values() if value[0].is_lean}
                        core = next((cpu for cpu in self.cpu_ids if cpu not in occupied), None)
                        if core is None:
                            continue
                    elif len(running) - lean_running >= self.python_workers:
                        continue
                    pending.remove(identifier)
                    used_gib += job.reserve_gib
                    executed += 1
                    future = pool.submit(execute_and_receipt, job, core, self.work_dir,
                                         self.runner, self.dag.environment, deps,
                                         self.production_lock)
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
                "planSha256": self.dag.plan_hash,
                "executed": executed, "cached": cached, "pending": len(pending),
                "blocked": len(blocked), "failure": failure, "jobBudget": self.job_budget,
                "jobBudgetExhausted": executed >= self.job_budget and bool(pending),
                "peakReservationLimitGiB": RESERVATION_GIB,
                "maxWorkers": self.max_workers, "maxLeanWorkers": self.cpu_count,
                "maxPythonWorkers": self.python_workers,
                "maxTotalWorkers": self.max_total_workers}


def execution_source_dag_summary(dag: Dag, work_dir: Path,
                                 production_lock: ProductionLock | None = None) -> dict[str, Any]:
    """Rebuild the completed DAG identity from validated bytes, never plan paths."""
    records: dict[str, Any] = {}
    receipt_chain: dict[str, str] = {}
    for identifier, job in dag.jobs.items():
        dependencies = {dep: dag.jobs[dep].fingerprint for dep in job.deps}
        receipt = valid_receipt(job, Path(receipt_path(work_dir, job)),
                                dag.environment, work_dir, dependencies, production_lock)
        require(receipt is not None, f"missing valid completed receipt: {identifier}")
        receipt_digest = canonical_hash(receipt)
        receipt_chain[identifier] = receipt_digest
        source_records: dict[str, str] = {}
        closure = None
        if job.is_lean:
            closure = load_json(Path(receipt["projectClosureRecord"]))
            for module in closure["modules"]:
                source_records[module["module"]] = module["sourceSha256"]
        records[identifier] = {
            "fingerprint": receipt["fingerprint"], "dependencies": receipt["dependencies"],
            "sourceSha256": source_records,
            "inputSha256": receipt["inputSha256"],
            "staticInputSha256": receipt["staticInputSha256"],
            "projectClosureDigest": receipt.get("projectClosureDigest"),
            "artifactSha256": receipt.get("artifactSha256"),
            "receiptSha256": receipt_digest,
        }
    execution = {"schema": "elkies28-source-bound-execution-dag-v1",
                 "planSha256": dag.plan_hash, "jobs": records}
    return {"schema": "elkies28-completed-execution-identity-v2-module-bundles",
            "planSha256": dag.plan_hash,
            "executionDagSha256": canonical_hash(execution),
            "receiptChainSha256": canonical_hash(receipt_chain),
            "receiptChain": receipt_chain, "sourceBoundJobs": len(records)}


def dry_run_summary(dag: Dag, start: int, stop: int, work_dir: Path,
                    max_workers: int, lean_gib: int, jobs_budget: int,
                    python_workers: int = DEFAULT_PYTHON_WORKERS,
                    cpu_ids: list[int] | None = None) -> dict[str, Any]:
    counts = Counter(job.kind for job in dag.jobs.values())
    max_workers = min(max_workers, 3)
    cpu_count = len(cpu_ids) if cpu_ids is not None else 3
    max_lean_workers = min(max_workers,
                           (RESERVATION_GIB - PYTHON_HEADROOM_GIB) // lean_gib,
                           cpu_count)
    environment = dag.environment
    generated_sources = sorted({job.source for job in dag.jobs.values()
                                if job.is_lean and job.source})
    missing_generated = [source for source in generated_sources if not Path(source).is_file()]
    return {
        "schema": "elkies28-non-scalar-dag-dry-run-v5-module-bundles", "dryRun": True,
        "requestedDagAccepted": False, "fullDagAccepted": False,
        "formalProofCompleted": False,
        "start": start, "stop": stop, "rows": stop - start, "leafSize": LEAF_SIZE,
        "batchSize": dag.batch_size,
        "batchGenerationJobs": sum(job.action == "generate-batch" for job in dag.jobs.values()),
        "batchLeanJobs": sum(job.id.startswith("batch:") for job in dag.jobs.values()),
        "batchIntervalJobs": sum(job.action_data.get("aggregateKind") == "batch-interval"
                                 for job in dag.jobs.values()),
        "leafCount": len(dag.leaf_intervals), "firstLeaf": dag.leaf_intervals[0],
        "lastLeaf": dag.leaf_intervals[-1], "jobCounts": dict(sorted(counts.items())),
        "totalJobs": len(dag.jobs), "planSha256": dag.plan_hash,
        "driverSha256": DRIVER_SHA256, "environmentManifestSha256": environment.manifest_sha256,
        "missingGeneratedSourceCount": len(missing_generated),
        "missingGeneratedSources": missing_generated,
        "lakeSetupRequired": False, "usesLeanPath": True,
        "capturedLeanPathEntryCount": len(environment.captured_lean_path.split(os.pathsep)),
        "effectiveLeanPath": environment.lean_path,
        "sharedArtifactCount": len(environment.generic_artifacts),
        "sharedArtifactDigest": environment.shared_digest,
        "columnPolicy": "exact prepared Common plus 93 block bindings; zero redundant global compile jobs",
        "preparedColumnBindingCount": len(environment.column_bindings),
        "preparedColumnBindingDigest": environment.column_digest,
        "productionReady": environment.preparation.get("productionReady", False),
        "productionReadinessScope": "frozen environment only; never a proof or DAG-acceptance claim",
        "unifiedArtifactRoot": str(environment.artifact_root),
        "unifiedFrozenModuleCount": len(environment.unified_bindings),
        "unifiedFrozenArtifactBundleFileCount": sum(
            len(record["artifactBundle"]["files"])
            for record in environment.unified_bindings.values()),
        "genuineQueryReceipts": environment.preparation.get("genuineQueryReceipts", []),
        "defaultProductionWorkers": DEFAULT_MAX_WORKERS,
        "defaultProductionPythonWorkers": DEFAULT_PYTHON_WORKERS,
        "defaultProductionCommand": "--max-workers 2 --python-workers 16",
        "forbiddenModule": FORBIDDEN_IMPORT, "leanReserveGiB": lean_gib,
        "totalReserveGiB": RESERVATION_GIB, "headroomGiB": HEADROOM_GIB,
        "maxWorkers": max_workers, "maxLeanWorkers": max_lean_workers,
        "maxPythonWorkers": python_workers,
        "maxTotalWorkers": max_workers + python_workers, "jobsBudget": jobs_budget,
        "receiptValidation": "not attempted in dry-run; generated file bytes are never fabricated",
        "projectClosure": "recursively resolved and byte-verified before every execution or cache reuse",
        "remainingExecutionPrecondition": "generated source jobs and every planned Lean/audit/cache receipt must validate for the requested interval",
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
    parser.add_argument("--max-workers", type=int, default=DEFAULT_MAX_WORKERS,
                        help="maximum concurrent Lean jobs, within 1..3 (default: 2)")
    parser.add_argument("--python-workers", type=int, default=DEFAULT_PYTHON_WORKERS,
                        help="maximum concurrent Python/source/audit jobs, within 1..32 (default: 16)")
    parser.add_argument("--lean-reserve-gib", type=int, default=DEFAULT_LEAN_GIB)
    parser.add_argument("--batch-size", type=int, default=0,
                        help="opt-in rows per Batch within each aligned leaf; 0 preserves legacy Row mode")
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
    if args.batch_size < 0:
        parser.error("--batch-size must be nonnegative (0 is legacy Row mode)")
    if not (1 <= args.max_workers <= 3):
        parser.error("--max-workers must be within 1..3")
    if not (1 <= args.python_workers <= MAX_PYTHON_WORKERS):
        parser.error("--python-workers must be within 1..32")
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
                        environment, args.lean_reserve_gib, args.batch_size)
        if args.dry_run:
            print(json.dumps(dry_run_summary(dag, args.start, args.stop, work_dir,
                                             args.max_workers, args.lean_reserve_gib,
                                             args.jobs, args.python_workers,
                                             args.cpu_ids), indent=2, sort_keys=True))
            return 0
        # ProductionLock opens every directory before entering its critical section.
        # Create a fresh work directory first, rather than reaching this mkdir only
        # after the lock has already rejected the missing directory.
        if args.jobs:
            work_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
        with ProductionLock(args.root.resolve(), args.workspace.resolve(),
                            args.build_root.resolve(), work_dir) as production_lock:
            require(environment.preparation.get("productionReady") is True and
                    environment.preparation.get("genuineQueryReceipts"),
                    "production requires authenticated source-bound Lake queries; dry-run alone is not proof execution")
            runner = RealRunner(environment, args.timeout)
            # Only opt-in Batch mode receives borrowed lock ownership for source
            # publication tokens. Legacy Row mode retains the exact None plumbing.
            publication_lock = production_lock if args.batch_size else None
            result = Scheduler(dag, work_dir, args.max_workers, args.lean_reserve_gib,
                               args.jobs, runner, args.cpu_ids, publication_lock,
                               args.python_workers).run()
            result.update({"schema": "elkies28-non-scalar-dag-run-v5-module-bundles",
                           "start": args.start, "stop": args.stop,
                           "batchSize": args.batch_size,
                           "totalJobs": len(dag.jobs), "requestedDagAccepted": False,
                           "fullDagAccepted": False, "formalProofCompleted": False})
            if result["complete"] and result["finalReceiptValid"]:
                execution = execution_source_dag_summary(dag, work_dir, publication_lock)
                require(execution["sourceBoundJobs"] == len(dag.jobs) and
                        execution.get("executionDagSha256") and execution.get("receiptChainSha256"),
                        "completed DAG lacks a complete execution identity")
                result.update(execution)
                result["requestedDagAccepted"] = True
                result["fullDagAccepted"] = args.start == 0 and args.stop == NON_SCALAR_ROWS
                result["formalProofCompleted"] = result["fullDagAccepted"]
            else:
                result.update({"executionDagSha256": None, "receiptChainSha256": None,
                               "receiptChain": {}, "sourceBoundJobs": 0})
            if args.jobs or (work_dir / "receipts").exists():
                atomic_json(work_dir / "last-run.json", result)
        print(json.dumps(result, indent=2, sort_keys=True))
        if result["failure"]:
            return 1
        return 0 if result.get("requestedDagAccepted") is True else 2
    except (DriverError, OSError, ValueError, KeyError, TypeError, json.JSONDecodeError) as error:
        print(f"driver error: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
