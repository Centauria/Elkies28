#!/usr/bin/env python3
"""Authenticate and publish one private non-scalar Batch source to Root/proof.

Route A only: the canonical module path below ``ROOT/proof`` is authoritative;
no private Lean import binding is created.  The independent Batch checker and
Row checker are rerun for both fresh publication and cached-source validation.
This module performs Python source/control audits only, never Lean/Lake or proof
completion.  A Batch has one module artifact when a separate real Lean job later
builds it; this module creates neither row oleans nor row execution receipts.

The caller must hold the driver's production lock.  ``driver_lock_token`` makes
that ownership explicit without taking a second overlapping lock, and a small
in-process per-target mutex closes races between driver worker threads.
"""
from __future__ import annotations

import copy
import fcntl
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tempfile
import threading
from contextlib import contextmanager
from dataclasses import dataclass
from typing import Any, Iterator, Mapping

import generate_non_scalar_batch as batch_generator
import shard_plan

ROOT = Path(__file__).resolve().parents[2]
BATCH_GENERATOR_SHA256 = "25ad842eadf0e27cec2cbbdd6de5679a9ceecffdff36239bd5dce46a73eca823"
INDEPENDENT_CHECKER_SHA256 = "d8eb35d4ce2157dda18a7bb583889edede3fc13691d9a1dfd3c399dc075f8ef7"
INDEPENDENT_CHECKER_RELATIVE = "scripts/non-scalar/check_non_scalar_batch.py"
PUBLICATION_SCHEMA = "elkies28-non-scalar-batch-source-publication-v1"
PUBLICATION_BOUNDARY = "Source publication only; no Lean compilation or proof verification performed."
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
MODULE_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")


class BatchPublicationError(ValueError):
    """Authenticated source validation or publication failed closed."""


class PublicationLockError(BatchPublicationError):
    """The required production/target ownership discipline is absent."""


class SourceCollisionError(BatchPublicationError):
    """The canonical target is divergent, non-regular, or otherwise unsafe."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise BatchPublicationError(message)


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _checked_sha(value: Any, label: str) -> str:
    require(isinstance(value, str) and SHA256_RE.fullmatch(value) is not None,
            f"{label} is not a lowercase SHA-256 digest")
    return value


def _absolute(path: Path, label: str) -> Path:
    require(isinstance(path, Path) and path.is_absolute(), f"{label} must be absolute: {path}")
    return path


def _root(path: Path) -> Path:
    _absolute(path, "repository root")
    resolved = path.resolve(strict=True)
    require(resolved.is_dir(), f"repository root is not a directory: {path}")
    return resolved


def _relative_parts(value: Any, label: str) -> tuple[str, ...]:
    require(type(value) is str and value and "\x00" not in value,
            f"{label} must be a nonempty relative POSIX path")
    pure = PurePosixPath(value)
    require(not pure.is_absolute(), f"{label} must not be absolute: {value}")
    parts = value.split("/")
    require(all(part not in ("", ".", "..") for part in parts),
            f"{label} contains an empty/dot/parent component: {value}")
    require(tuple(pure.parts) == tuple(parts), f"{label} is not canonical POSIX syntax: {value}")
    return tuple(parts)


def _lexical_inside(root: Path, path: Path, label: str) -> Path:
    candidate = path.absolute()
    try:
        relative = candidate.relative_to(root)
    except ValueError as error:
        raise BatchPublicationError(f"{label} escapes repository root: {path}") from error
    require(all(part not in ("", ".", "..") for part in relative.parts),
            f"{label} contains a parent/dot component: {path}")
    return candidate


def _lstat(path: Path) -> os.stat_result | None:
    try:
        return os.lstat(path)
    except FileNotFoundError:
        return None


def _require_regular_stat(path: Path, label: str) -> os.stat_result:
    info = _lstat(path)
    require(info is not None, f"missing {label}: {path}")
    require(stat.S_ISREG(info.st_mode) and not stat.S_ISLNK(info.st_mode),
            f"{label} is not a non-symlink regular file: {path}")
    return info


def _safe_parents(root: Path, path: Path, *, allow_missing: bool = False) -> None:
    candidate = _lexical_inside(root, path, "path")
    relative_parent = candidate.parent.relative_to(root)
    current = root
    for part in relative_parent.parts:
        current = current / part
        info = _lstat(current)
        if info is None and allow_missing:
            continue
        require(info is not None and stat.S_ISDIR(info.st_mode) and
                not stat.S_ISLNK(info.st_mode),
                f"unsafe/missing/symlink path parent: {current}")


def _safe_directory(root: Path, path: Path, label: str) -> Path:
    candidate = _lexical_inside(root, path, label)
    _safe_parents(root, candidate)
    info = _lstat(candidate)
    require(info is not None and stat.S_ISDIR(info.st_mode) and
            not stat.S_ISLNK(info.st_mode), f"{label} is not a non-symlink directory: {path}")
    return candidate


_READ_METADATA_FIELDS = ("st_dev", "st_ino", "st_mode", "st_nlink", "st_size",
                         "st_mtime_ns", "st_uid", "st_gid")


def _read_metadata_stable(before: os.stat_result, after: os.stat_result) -> bool:
    return all(getattr(before, name) == getattr(after, name)
               for name in _READ_METADATA_FIELDS)


def _read_stat_stable(before: os.stat_result, after: os.stat_result) -> bool:
    """Ignore read bookkeeping; callers authenticate the actual file bytes."""
    return _read_metadata_stable(before, after)


def _read_observations_stable(observations: tuple[os.stat_result, ...]) -> bool:
    """Atime and ctime are not proof evidence and are deliberately ignored."""
    return bool(observations) and all(
        _read_metadata_stable(observations[0], current) for current in observations[1:])


def _read_regular(path: Path, label: str) -> bytes:
    before = _require_regular_stat(path, label)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    descriptor = os.open(path, flags)
    try:
        opened = os.fstat(descriptor)
        require(stat.S_ISREG(opened.st_mode), f"{label} changed to a non-regular file: {path}")
        require((opened.st_dev, opened.st_ino) == (before.st_dev, before.st_ino),
                f"{label} was replaced while opening: {path}")
        with os.fdopen(descriptor, "rb", closefd=False) as stream:
            data = stream.read()
        after = os.fstat(descriptor)
    finally:
        os.close(descriptor)
    current = _require_regular_stat(path, label)
    require(_read_observations_stable((before, opened, after, current)),
            f"{label} changed while being read: {path}")
    return data


def _read_root_file(root: Path, relative: str, label: str) -> tuple[Path, bytes]:
    parts = _relative_parts(relative, label)
    path = root.joinpath(*parts)
    _safe_parents(root, path)
    return path, _read_regular(path, label)


def _json_object(data: bytes, label: str) -> dict[str, Any]:
    def unique(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        result: dict[str, Any] = {}
        for key, value in pairs:
            require(key not in result, f"duplicate JSON key in {label}: {key}")
            result[key] = value
        return result
    try:
        value = json.loads(data, object_pairs_hook=unique)
    except json.JSONDecodeError as error:
        raise BatchPublicationError(f"invalid {label} JSON: {error}") from error
    require(type(value) is dict, f"{label} must be a JSON object")
    return value


def _canonical_target(root: Path, manifest: dict[str, Any]) -> Path:
    require(manifest.get("schema") == batch_generator.SCHEMA and
            manifest.get("schemaVersion") == batch_generator.SCHEMA_VERSION and
            manifest.get("mode") == batch_generator.MODE and
            manifest.get("proofBoundary") == batch_generator.PROOF_BOUNDARY,
            "wrong Batch manifest schema/version/mode/proof boundary")
    coverage = manifest.get("coverage")
    require(type(coverage) is dict, "missing Batch coverage")
    start, stop = coverage.get("start"), coverage.get("stop")
    require(type(start) is int and type(stop) is int and 0 <= start < stop <= 133640,
            "invalid Batch coverage interval")
    require(coverage == {"start": start, "stop": stop, "rowCount": stop - start,
                         "rowNumbers": list(range(start, stop))},
            "Batch coverage is not exact ordered contiguous coverage")
    interval = manifest.get("sourcePlanInterval")
    require(type(interval) is dict and type(interval.get("start")) is int and
            type(interval.get("stop")) is int and
            0 <= interval["start"] <= start < stop <= interval["stop"] <= 133640,
            "invalid source-plan interval")
    shard = f"R{interval['start']:06d}R{interval['stop']:06d}"
    require(interval == {"start": interval["start"], "stop": interval["stop"],
                         "rowCount": interval["stop"] - interval["start"], "shard": shard},
            "source-plan interval/shard mismatch")
    module = f"NonScalar.GeneratedShards.{shard}.Batch{start:06d}{stop:06d}"
    filename = f"Batch{start:06d}{stop:06d}.lean"
    require(MODULE_RE.fullmatch(module) is not None, "invalid generated Batch module")
    batch = manifest.get("batch")
    require(type(batch) is dict and batch.get("module") == module and
            batch.get("path") == filename,
            "Batch module/path does not match its authenticated interval and shard")
    require(type(batch.get("bytes")) is int and batch["bytes"] > 0 and
            SHA256_RE.fullmatch(str(batch.get("sha256", ""))) is not None,
            "invalid Batch byte/hash binding")
    return root / "proof" / Path(*module.split(".")).with_suffix(".lean")


@dataclass(frozen=True)
class _Pair:
    root: Path
    directory: Path
    manifest_path: Path
    manifest_bytes: bytes
    manifest_sha256: str
    batch_path: Path
    batch_bytes: bytes
    batch_sha256: str
    manifest: dict[str, Any]
    target: Path


def _load_pair(root: Path, directory: Path) -> _Pair:
    private = _safe_directory(root, directory, "private Batch directory")
    proof = root / "proof"
    require(private != proof and proof not in private.parents,
            f"Batch input must remain private, not Root/proof: {private}")
    manifest_path = private / batch_generator.MANIFEST_NAME
    manifest_bytes = _read_regular(manifest_path, "private Batch manifest")
    manifest = _json_object(manifest_bytes, "private Batch manifest")
    require(manifest_bytes == batch_generator.canonical_json(manifest),
            "private Batch manifest is not canonical JSON bytes")
    target = _canonical_target(root, manifest)
    batch_path = private / manifest["batch"]["path"]
    batch_bytes = _read_regular(batch_path, "private Batch source")
    require({entry.name for entry in private.iterdir()} ==
            {batch_generator.MANIFEST_NAME, batch_path.name},
            "private Batch directory must contain exactly BatchManifest.json and one Batch source")
    require(len(batch_bytes) == manifest["batch"]["bytes"] and
            _sha256(batch_bytes) == manifest["batch"]["sha256"],
            "private Batch bytes/hash differ from manifest")
    return _Pair(root, private, manifest_path, manifest_bytes, _sha256(manifest_bytes),
                 batch_path, batch_bytes, _sha256(batch_bytes), manifest, target)


def _binding_path(root: Path, record: Any, label: str) -> tuple[Path, bytes, str]:
    require(type(record) is dict, f"missing {label} binding")
    path, data = _read_root_file(root, record.get("path"), f"{label} path")
    expected = _checked_sha(record.get("sha256"), f"{label} SHA")
    require(_sha256(data) == expected, f"current {label} bytes differ from manifest pin")
    return path, data, expected


def _verify_raw_sources(root: Path, plan: dict[str, Any], binding: dict[str, Any]) -> None:
    raw = binding.get("rawSourceSha256")
    require(raw == plan.get("sources") == shard_plan.EXPECTED,
            "manifest/plan raw-source pins differ from the planner's independent pins")
    for name, expected in raw.items():
        path = root / ".scratch" / "non-scalar-pilot" / "input" / name
        _safe_parents(root, path)
        data = _read_regular(path, f"pinned raw source {name}")
        require(_sha256(data) == expected, f"pinned raw source changed: {name}")


def _verify_bindings(pair: _Pair) -> dict[str, Path]:
    root, manifest = pair.root, pair.manifest
    bindings = manifest.get("bindings")
    require(type(bindings) is dict, "missing Batch tool/plan bindings")
    plan_path, plan_bytes, _ = _binding_path(root, bindings.get("sourcePlan"), "source plan")
    plan = _json_object(plan_bytes, "source plan")
    source_binding = bindings["sourcePlan"]
    require(plan.get("schema") == source_binding.get("schema") ==
            "elkies28-non-scalar-source-plan-v1", "wrong source-plan schema binding")
    interval = manifest["sourcePlanInterval"]
    require(plan.get("start") == interval["start"] and plan.get("stop") == interval["stop"],
            "source-plan interval differs from Batch manifest")
    planner_path, _, planner_sha = _binding_path(
        root, {"path": source_binding.get("plannerPath"),
               "sha256": source_binding.get("plannerSha256")}, "planner")
    replay_path, _, replay_sha = _binding_path(
        root, {"path": source_binding.get("replayDataPath"),
               "sha256": source_binding.get("replayDataSha256")}, "replay data")
    require(planner_path == root / "scripts/non-scalar/shard_plan.py" and
            replay_path == root / "scripts/non-scalar/replay_data.py" and
            plan.get("generatorSha256") == planner_sha and
            plan.get("replayDataSha256") == replay_sha,
            "planner/replay binding differs from current source plan")
    _verify_raw_sources(root, plan, source_binding)
    row_generator, _, _ = _binding_path(root, bindings.get("rowGenerator"), "Row generator")
    row_checker, _, _ = _binding_path(root, bindings.get("rowChecker"), "Row checker")
    batch_path, _, batch_sha = _binding_path(root, bindings.get("batchGenerator"), "Batch generator")
    require(batch_path == root / "scripts/non-scalar/generate_non_scalar_batch.py" and
            batch_sha == BATCH_GENERATOR_SHA256,
            "Batch generator differs from the selected committed generator pin")
    return {"plan": plan_path, "rowGenerator": row_generator,
            "rowChecker": row_checker, "batchGenerator": batch_path,
            "planner": planner_path, "replay": replay_path}


def _row_directory_and_verify(pair: _Pair) -> Path:
    rows = pair.manifest.get("rows")
    expected_count = pair.manifest["coverage"]["rowCount"]
    require(type(rows) is list and len(rows) == expected_count and rows,
            "Batch manifest has wrong/missing row ledger")
    parent: Path | None = None
    for expected_row, record in zip(pair.manifest["coverage"]["rowNumbers"], rows):
        require(type(record) is dict and record.get("row") == expected_row,
                "Batch manifest row order/coverage mismatch")
        source = record.get("source")
        require(type(source) is dict, f"row {expected_row}: missing source binding")
        parts = _relative_parts(source.get("path"), f"row {expected_row} source path")
        require(parts[-1] == f"Row{expected_row:05d}.lean",
                f"row {expected_row}: wrong source filename")
        path, data = _read_root_file(pair.root, source["path"], f"row {expected_row} source")
        if parent is None:
            parent = path.parent
        require(path.parent == parent, "Batch Row sources do not share one complete shard directory")
        require(type(source.get("bytes")) is int and source["bytes"] == len(data) and
                _sha256(data) == _checked_sha(source.get("sha256"), "Row source SHA"),
                f"row {expected_row}: current source bytes/hash differ from Batch manifest")
    assert parent is not None
    return parent


def _default_checker(root: Path) -> Path:
    return root.joinpath(*INDEPENDENT_CHECKER_RELATIVE.split("/"))


def _audit_link(root: Path, audit_root: Path, source: Path, label: str) -> Path:
    """Link one validated regular file into an isolated same-relative-path view."""
    _safe_parents(root, source)
    before = _require_regular_stat(source, label)
    destination = audit_root / source.relative_to(root)
    destination.parent.mkdir(parents=True, exist_ok=True)
    os.link(source, destination, follow_symlinks=False)
    after = _require_regular_stat(source, label)
    linked = _require_regular_stat(destination, f"isolated {label}")
    identity = lambda info: (info.st_dev, info.st_ino)
    require(identity(before) == identity(after) == identity(linked),
            f"{label} changed while constructing isolated audit")
    return destination


def _run_independent_checker(pair: _Pair, paths: dict[str, Path], rows: Path,
                             checker: Path, checker_sha: str, timeout: float) -> dict[str, Any]:
    _lexical_inside(pair.root, checker, "independent Batch checker")
    _safe_parents(pair.root, checker)
    checker_bytes = _read_regular(checker, "independent Batch checker")
    require(_sha256(checker_bytes) == _checked_sha(checker_sha, "independent checker SHA"),
            "independent Batch checker differs from its pinned bytes")
    coverage = pair.manifest["coverage"]
    environment = os.environ.copy()
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    # Once published, the canonical Batch correctly shares the real Row shard,
    # but check_shard_rows.py intentionally requires an exact Row-only file set.
    # The checker also binds repository-relative Row/tool paths.  Preserve both
    # disciplines with a private mirror at identical relative paths; never move,
    # hide, or delete a Root source to make validation pass.
    with tempfile.TemporaryDirectory(prefix=".batch-publication-audit-",
                                     dir=pair.directory.parent) as temporary:
        audit_root = Path(temporary) / "root"
        audit_root.mkdir()
        audit_checker = _audit_link(pair.root, audit_root, checker,
                                    "independent Batch checker")
        audit_paths = {name: _audit_link(pair.root, audit_root, path, f"audit {name}")
                       for name, path in paths.items()}
        for name in shard_plan.EXPECTED:
            raw = pair.root / ".scratch" / "non-scalar-pilot" / "input" / name
            _audit_link(pair.root, audit_root, raw, f"audit raw source {name}")
        interval = pair.manifest["sourcePlanInterval"]
        audit_names = ["Interval.lean"] + [
            f"Row{row:05d}.lean" for row in range(interval["start"], interval["stop"])
        ]
        for name in audit_names:
            _audit_link(pair.root, audit_root, rows / name, f"audit Row source {name}")
        audit_out = _audit_link(pair.root, audit_root, pair.batch_path,
                                "private Batch source").parent
        linked_manifest = _audit_link(pair.root, audit_root, pair.manifest_path,
                                      "private Batch manifest")
        require(linked_manifest.parent == audit_out, "isolated Batch output path mismatch")
        command = [
            sys.executable, str(audit_checker), "--start", str(coverage["start"]),
            "--stop", str(coverage["stop"]), "--plan", str(audit_paths["plan"]),
            "--rows", str(audit_root / rows.relative_to(pair.root)),
            "--out", str(audit_out),
            "--row-generator", str(audit_paths["rowGenerator"]),
            "--row-checker", str(audit_paths["rowChecker"]),
            "--plan-sha256", pair.manifest["bindings"]["sourcePlan"]["sha256"],
            "--row-generator-sha256", pair.manifest["bindings"]["rowGenerator"]["sha256"],
            "--row-checker-sha256", pair.manifest["bindings"]["rowChecker"]["sha256"],
        ]
        try:
            result = subprocess.run(command, cwd=audit_root, env=environment,
                                    stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                    stderr=subprocess.PIPE, timeout=timeout, check=False)
        except subprocess.TimeoutExpired as error:
            raise BatchPublicationError(f"independent Batch checker timed out after {timeout} seconds") from error
    if result.returncode != 0:
        detail = (result.stderr + result.stdout).decode("utf-8", errors="replace")[-4000:]
        raise BatchPublicationError(f"independent Batch checker rejected the private pair:\n{detail}")
    audit = _json_object(result.stdout, "independent Batch checker result")
    expected = {
        "schema": batch_generator.SCHEMA, "coverage": coverage,
        "batchSha256": pair.batch_sha256, "manifestSha256": pair.manifest_sha256,
        "rowCount": coverage["rowCount"], "imports": len(pair.manifest.get("imports", [])),
        "proofBoundary": batch_generator.PROOF_BOUNDARY,
    }
    for key, value in expected.items():
        require(audit.get(key) == value, f"independent Batch checker result mismatch: {key}")
    return audit


def _validate(pair: _Pair, checker: Path, checker_sha: str, timeout: float) -> dict[str, Any]:
    paths = _verify_bindings(pair)
    rows = _row_directory_and_verify(pair)
    audit = _run_independent_checker(pair, paths, rows, checker, checker_sha, timeout)
    # The checker has returned; close the read/execute windows before using bytes.
    after = _load_pair(pair.root, pair.directory)
    require(after.target == pair.target and after.manifest_bytes == pair.manifest_bytes and
            after.batch_bytes == pair.batch_bytes,
            "private Batch/manifest changed during independent validation")
    _verify_bindings(after)
    _row_directory_and_verify(after)
    return audit


class ProductionLockToken:
    """Explicit borrowed ownership of the driver's existing production lock."""

    def __init__(self, root: Path, descriptors: list[int]):
        self.root = root
        self._descriptors = descriptors
        self._closed = False
        self._mutex = threading.Lock()

    def close(self) -> None:
        with self._mutex:
            if self._closed:
                return
            self._closed = True
            # Never LOCK_UN: each descriptor is a dup of the driver's open file
            # description, so unlocking here would also drop the driver's lock.
            while self._descriptors:
                os.close(self._descriptors.pop())

    def __enter__(self) -> "ProductionLockToken":
        self.assert_owned(self.root)
        return self

    def __exit__(self, exc_type: Any, exc: Any, traceback: Any) -> None:
        self.close()

    def assert_owned(self, root: Path) -> None:
        require(root == self.root, f"lock token belongs to another repository root: {root}")
        with self._mutex:
            require(not self._closed and self._descriptors,
                    "Batch production lock token is closed")
            try:
                for descriptor in self._descriptors:
                    fcntl.flock(descriptor, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except (BlockingIOError, OSError) as error:
                raise PublicationLockError("driver production lock is not currently owned") from error
        _safe_directory(root, root / "proof", "trusted Root/proof")


def driver_lock_token(production_lock: Any, root: Path = ROOT) -> ProductionLockToken:
    """Borrow/assert all descriptors of an entered driver ``ProductionLock``.

    The driver exposes ``descriptors`` after ``__enter__``.  Duplicating those
    descriptors and flocking them asserts ownership without creating lock files
    or a second writer protocol.  The token never unlocks the driver's shared
    open-file descriptions.  Use it only inside the driver's ``with`` block.
    """
    root = _root(root)
    descriptors = getattr(production_lock, "descriptors", None)
    require(type(descriptors) is list and descriptors and
            all(type(item) is int and item >= 0 for item in descriptors),
            "an entered driver ProductionLock with descriptors is required")
    proof_info = _lstat(root / "proof")
    require(proof_info is not None and stat.S_ISDIR(proof_info.st_mode),
            "missing trusted Root/proof for production lock")
    duplicates: list[int] = []
    try:
        proof_covered = False
        for descriptor in descriptors:
            duplicate = os.dup(descriptor)
            duplicates.append(duplicate)
            info = os.fstat(duplicate)
            proof_covered |= ((info.st_dev, info.st_ino) ==
                              (proof_info.st_dev, proof_info.st_ino))
            fcntl.flock(duplicate, fcntl.LOCK_EX)
        require(proof_covered, "driver production lock does not cover trusted Root/proof")
    except Exception:
        while duplicates:
            os.close(duplicates.pop())
        raise
    return ProductionLockToken(root, duplicates)


_TARGET_LOCKS_GUARD = threading.Lock()
_TARGET_LOCKS: dict[tuple[str, str], threading.RLock] = {}


@contextmanager
def _target_lock(token: ProductionLockToken, target: Path) -> Iterator[None]:
    token.assert_owned(token.root)
    key = (str(token.root), str(target.relative_to(token.root)))
    with _TARGET_LOCKS_GUARD:
        lock = _TARGET_LOCKS.setdefault(key, threading.RLock())
    with lock:
        token.assert_owned(token.root)
        yield


def _assert_target_location(root: Path, target: Path) -> None:
    _safe_parents(root, target, allow_missing=True)
    info = _lstat(target)
    if info is not None:
        require(stat.S_ISREG(info.st_mode) and not stat.S_ISLNK(info.st_mode),
                f"canonical Batch target is symlink/non-regular: {target}")


def _ensure_target_parent(root: Path, target: Path, *, create: bool) -> None:
    _safe_directory(root, root / "proof", "trusted Root/proof")
    relative = target.parent.relative_to(root / "proof")
    current = root / "proof"
    for part in relative.parts:
        current = current / part
        info = _lstat(current)
        if info is None:
            require(create, f"canonical Batch target parent is missing: {current}")
            try:
                current.mkdir(mode=0o755)
            except FileExistsError:
                pass
            info = _lstat(current)
        require(info is not None and stat.S_ISDIR(info.st_mode) and
                not stat.S_ISLNK(info.st_mode),
                f"canonical Batch parent is missing/non-directory/symlink: {current}")


def _fsync_directory(path: Path) -> None:
    descriptor = os.open(path, os.O_RDONLY | os.O_DIRECTORY | getattr(os, "O_NOFOLLOW", 0))
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)


def _write_temporary(target: Path, payload: bytes, expected_sha: str) -> Path:
    descriptor, name = tempfile.mkstemp(dir=target.parent, prefix=f".{target.name}.",
                                        suffix=".tmp")
    temporary = Path(name)
    try:
        with os.fdopen(descriptor, "wb", closefd=True) as stream:
            os.fchmod(stream.fileno(), 0o644)
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
        require(_sha256(_read_regular(temporary, "temporary Batch source")) == expected_sha,
                "temporary Batch source hash mismatch")
        return temporary
    except Exception:
        try:
            os.close(descriptor)
        except OSError:
            pass
        temporary.unlink(missing_ok=True)
        raise


def _target_bytes(target: Path) -> tuple[bytes | None, str | None]:
    info = _lstat(target)
    if info is None:
        return None, None
    require(stat.S_ISREG(info.st_mode) and not stat.S_ISLNK(info.st_mode),
            f"canonical Batch target is symlink/non-regular: {target}")
    data = _read_regular(target, "canonical Batch source")
    return data, _sha256(data)


def _stable_binding(pair: _Pair) -> dict[str, Any]:
    return {
        "schema": PUBLICATION_SCHEMA,
        "canonicalPath": str(pair.target),
        "rootRelativePath": pair.target.relative_to(pair.root).as_posix(),
        "module": pair.manifest["batch"]["module"],
        "coverage": copy.deepcopy(pair.manifest["coverage"]),
        "batchSha256": pair.batch_sha256,
        "manifestSha256": pair.manifest_sha256,
        "sourceAfterSha256": pair.batch_sha256,
        "privateBatchPath": str(pair.batch_path),
        "privateManifestPath": str(pair.manifest_path),
        "proofBoundary": PUBLICATION_BOUNDARY,
    }


def _receipt(pair: _Pair, before_sha: str | None, before_bytes: int | None,
             created: bool, audit: dict[str, Any]) -> dict[str, Any]:
    stable = _stable_binding(pair)
    return {
        **stable,
        "sourceBindingDigest": _sha256(batch_generator.canonical_json(stable)),
        "sourceBeforeSha256": before_sha,
        "sourceBeforeBytes": before_bytes,
        "sourceAfterBytes": len(pair.batch_bytes),
        "sourceState": "newly-created" if created else "already-identical",
        "sourceCreated": created,
        "batchGeneratorSha256": pair.manifest["bindings"]["batchGenerator"]["sha256"],
        "sourcePlanSha256": pair.manifest["bindings"]["sourcePlan"]["sha256"],
        "rowGeneratorSha256": pair.manifest["bindings"]["rowGenerator"]["sha256"],
        "rowCheckerSha256": pair.manifest["bindings"]["rowChecker"]["sha256"],
        "independentAudit": audit,
        "artifactPolicy": "one Batch module source only; no row oleans or row receipts",
    }


def _publish(pair: _Pair, audit: dict[str, Any], *, create: bool) -> dict[str, Any]:
    root, target = pair.root, pair.target
    _ensure_target_parent(root, target, create=create)
    _assert_target_location(root, target)
    before, before_sha = _target_bytes(target)
    before_bytes = len(before) if before is not None else None
    if before is not None:
        require(before == pair.batch_bytes and before_sha == pair.batch_sha256,
                f"refusing to replace divergent or differently owned frozen Batch source: {target}")
        # Cache validation must fail closed if this path was ever made writable
        # without the expected bytes; no write is needed for identical replay.
        require(_read_regular(pair.batch_path, "private Batch source") == pair.batch_bytes and
                _read_regular(pair.manifest_path, "private Batch manifest") == pair.manifest_bytes,
                "private Batch inputs changed during replay")
        return _receipt(pair, before_sha, before_bytes, False, audit)
    require(create, f"canonical published Batch source is missing: {target}")
    temporary: Path | None = None
    try:
        temporary = _write_temporary(target, pair.batch_bytes, pair.batch_sha256)
        # A non-cooperating creator is not part of the driver protocol.  Recheck
        # immediately before rename and fail rather than knowingly replacing it.
        concurrent, concurrent_sha = _target_bytes(target)
        if concurrent is not None:
            require(concurrent == pair.batch_bytes,
                    f"canonical Batch target was concurrently created with divergent bytes: {target}")
            temporary.unlink()
            temporary = None
            _fsync_directory(target.parent)
            return _receipt(pair, None, None, False, audit)
        os.replace(temporary, target)
        temporary = None
        _fsync_directory(target.parent)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
            _fsync_directory(target.parent)
    after, after_sha = _target_bytes(target)
    require(after == pair.batch_bytes and after_sha == pair.batch_sha256,
            f"canonical Batch source changed during/after publication: {target}")
    require(_read_regular(pair.batch_path, "private Batch source") == pair.batch_bytes and
            _read_regular(pair.manifest_path, "private Batch manifest") == pair.manifest_bytes,
            "private Batch inputs changed during publication")
    return _receipt(pair, None, None, True, audit)


def _execute(batch_directory: Path, production_lock: ProductionLockToken, root: Path,
             checker: Path | None, checker_sha: str, timeout: float,
             *, create: bool, expected_binding: Mapping[str, Any] | None) -> dict[str, Any]:
    root = _root(root)
    require(type(production_lock) is ProductionLockToken,
            "publish/validate requires an explicit driver production-lock token")
    production_lock.assert_owned(root)
    _absolute(batch_directory, "private Batch directory")
    initial = _load_pair(root, batch_directory)
    _assert_target_location(root, initial.target)
    with _target_lock(production_lock, initial.target):
        # Re-read and revalidate everything only after target ownership is held.
        current = _load_pair(root, batch_directory)
        require(current.target == initial.target,
                "Batch canonical target changed while acquiring target ownership")
        _assert_target_location(root, current.target)
        selected_checker = _default_checker(root) if checker is None else _absolute(
            checker, "independent Batch checker")
        require(type(timeout) in (int, float) and timeout > 0,
                "independent checker timeout must be positive")
        audit = _validate(current, selected_checker, checker_sha, float(timeout))
        receipt = _publish(current, audit, create=create)
    if expected_binding is not None:
        require(isinstance(expected_binding, Mapping), "expected source binding must be a mapping")
        require(expected_binding.get("sourceBindingDigest") == receipt["sourceBindingDigest"],
                "cached Batch source binding digest differs from current authenticated source")
        for key in _stable_binding(current):
            require(expected_binding.get(key) == receipt[key],
                    f"cached Batch source binding mismatch: {key}")
    return receipt


def publish_batch(batch_directory: Path, production_lock: ProductionLockToken, *,
                  root: Path = ROOT, independent_checker: Path | None = None,
                  independent_checker_sha256: str = INDEPENDENT_CHECKER_SHA256,
                  checker_timeout: float = 300) -> dict[str, Any]:
    """Validate and atomically publish a private Batch, or accept identical bytes.

    Returns a source-only receipt with before/after hashes.  A missing target is
    created with a unique same-directory temporary, fsync(file), os.replace and
    fsync(directory).  Existing divergent content is never intentionally
    replaced.  This is the generation/execution integration path.
    """
    return _execute(batch_directory, production_lock, root, independent_checker,
                    independent_checker_sha256, checker_timeout,
                    create=True, expected_binding=None)


def validate_published_batch(batch_directory: Path, production_lock: ProductionLockToken, *,
                             root: Path = ROOT, expected_binding: Mapping[str, Any] | None = None,
                             independent_checker: Path | None = None,
                             independent_checker_sha256: str = INDEPENDENT_CHECKER_SHA256,
                             checker_timeout: float = 300) -> dict[str, Any]:
    """Revalidate private inputs and current Root bytes on a cached-receipt path.

    No source is created.  Missing, divergent, replaced, symlinked or tampered
    Root/proof content fails closed.  Pass the prior publication receipt as
    ``expected_binding`` to bind its stable identity and sourceBindingDigest.
    """
    return _execute(batch_directory, production_lock, root, independent_checker,
                    independent_checker_sha256, checker_timeout,
                    create=False, expected_binding=expected_binding)


__all__ = [
    "BATCH_GENERATOR_SHA256", "INDEPENDENT_CHECKER_SHA256", "PUBLICATION_SCHEMA",
    "PUBLICATION_BOUNDARY", "BatchPublicationError", "PublicationLockError",
    "SourceCollisionError", "ProductionLockToken", "driver_lock_token",
    "publish_batch", "validate_published_batch",
]
