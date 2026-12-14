#!/usr/bin/env python3
"""Prepare the authenticated shared-artifact/column environment manifest.

This is the only component that hashes every generic build artifact.  It never
runs Lake/Lean and never creates setup JSON.  It writes the private unified
artifact-bundle overlay plus atomically publishes exactly ``--output`` as its
manifest.  The column side accepts only the verified 93-block final report and
its byte-exact producer receipts.  Rerun after any intentional environment change.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from drive_non_scalar import (  # noqa: E402
    COLUMN_COUNT, DRIVER_SHA256, ENVIRONMENT_SCHEMA, FORBIDDEN_IMPORT, MODULE_RE,
    PART_RE, PRODUCTION_LEAN_EXECUTABLE, PRODUCTION_LEAN_SHA256,
    PRODUCTION_LEAN_VERSION, SOURCES,
    audit_axiom_log, artifact_bundle_binding, DriverError, atomic_json, canonical_hash,
    require, sha256, stat_signature, within,
)


def validate_generic_source_bindings(path: Path, root: Path, workspace: Path) -> dict[str, Any]:
    require(sha256(path) == "06812088575728428c249603766b1f6b8ae7a5b30daf8114594f9a96f7ae4d99",
            "genuine generic source-binding record hash changed")
    data = read_json(path)
    require(data.get("schema") == "root-genuine-generic-source-bindings-v1" and
            data.get("genuineQueryExitStatus") == 0 and
            data.get("sourceBytesEqualRootAndWorkspace") is True and
            data.get("moduleCount") == 938 and
            data.get("rootCommit") == "8563a7e85380cd03fc1fac95fde749beb4c06dd1" and
            Path(data.get("root", "")).resolve() == root and
            Path(data.get("workspace", "")).resolve() == workspace,
            "not a successful genuine generic query binding")
    command = data.get("genuineLakeQueryCommand", [])
    require(command == ["lake", "--json", "--no-ansi", "query"] +
            [f"@/+{module}:olean" for module in ("NonScalar.DivisibleShardSupport",
                                                "NonScalar.Large48463RootCert",
                                                "NonScalar.OrdinaryPiOn", "NonScalar.ShardRowSupport")],
            "query is not the authenticated bounded four-root generic query")
    require(FORBIDDEN_IMPORT not in " ".join(command), "forbidden query module")
    log = Path(data["genuineLakeQueryLog"])
    require(sha256(log) == data["genuineLakeQueryLogSha256"], "stale genuine query log")
    mirrors = data.get("projectSourceMirrors", [])
    require(len(mirrors) == data.get("moduleCount") and
            len({m["module"] for m in mirrors}) == len(mirrors),
            "generic source bindings missing or duplicated")
    artifact_root = workspace / ".lake/build/lib/lean"
    for mirror in mirrors:
        module = mirror["module"]
        relative = Path(module.replace(".", "/"))
        root_source = root / "proof" / relative.with_suffix(".lean")
        workspace_source = workspace / "proof" / relative.with_suffix(".lean")
        workspace_artifact = artifact_root / relative.with_suffix(".olean")
        require(Path(mirror["rootSource"]) == root_source and
                Path(mirror["source"]) == workspace_source and
                Path(mirror["artifact"]) == workspace_artifact,
                f"wrong explicit binding paths: {module}")
        before_root, before_workspace = sha256(root_source), sha256(workspace_source)
        require(before_root == before_workspace == mirror["rootSourceSha256"] == mirror["sha256"],
                f"root/workspace source hash mismatch: {module}")
        require(sha256(workspace_artifact) == mirror["artifactSha256"],
                f"workspace query artifact hash mismatch: {module}")
        require(before_root == sha256(root_source) and before_workspace == sha256(workspace_source),
                f"source changed while binding: {module}")
    return {"sourceMirrors": mirrors, "queryLog": str(log),
            "queryLogSha256": data["genuineLakeQueryLogSha256"], "moduleCount": len(mirrors)}


def verify_column_source_mirrors(root: Path, workspace: Path) -> list[dict[str, Any]]:
    """Compare every Common/93 canonical source root against declared W.

    W artifacts are not considered: producer bindings are private. In particular,
    a still-running W query cannot become an undocumented alternate binding.
    """
    modules = ["NonScalar.GeneratedColumns.Common"]
    modules += [f"NonScalar.GeneratedColumns.Blocks.R{i:05d}R{min(i+1000,92638):05d}"
                for i in range(0, 92638, 1000)]
    result = []
    for module in modules:
        relative = Path(module.replace(".", "/") + ".lean")
        source, mirror = root / "proof" / relative, workspace / "proof" / relative
        before = sha256(source)
        require(before == sha256(mirror), f"Common/block root/W source differs: {module}")
        require(before == sha256(source) and before == sha256(mirror),
                f"Common/block source changed while binding: {module}")
        result.append({"module": module, "rootSource": str(source),
                       "workspaceSource": str(mirror), "sha256": before,
                       "rootAndWorkspaceByteEqual": True})
    require(len(result) == 94, "prepared source mirror coverage is incomplete")
    return result

def read_json(path: Path) -> dict[str, Any]:
    value = json.loads(path.read_text())
    require(type(value) is dict, f"not a JSON object: {path}")
    return value


def verify_receipt(receipt: dict[str, Any], module: str, source: Path,
                   output: Path, source_sha: str, output_sha: str) -> dict[str, Any]:
    require(receipt.get("module") == module and receipt.get("rc") == 0,
            f"producer receipt does not pass for {module}")
    require(Path(receipt.get("source", "")) == source and
            Path(receipt.get("output", "")) == output,
            f"producer source/output mismatch for {module}")
    require(receipt.get("source_sha256") == source_sha and
            receipt.get("olean_sha256") == output_sha,
            f"producer hash mismatch for {module}")
    require(receipt.get("timed_out") is False,
            f"producer timeout precondition failed for {module}")
    commands = receipt.get("command", [])
    require(type(commands) is list and "lean" in commands and
            str(source) in commands and str(output) in commands,
            f"producer command lacks exact source/artifact for {module}")
    lean_index = commands.index("lean")
    require(lean_index + 1 < len(commands) and commands[-1] == str(source) and
            "-o" in commands[lean_index + 1:] and
            commands[commands.index("-o", lean_index + 1) + 1] == str(output),
            f"producer Lean source/output argument roles are wrong for {module}")
    require(not any(str(token).startswith("-DmaxHeartbeats") or
                    str(token).startswith("-DmaxRecDepth") for token in commands),
            f"producer command overrides heartbeat/recursion limits for {module}")
    # Strict scanning proves that the inherited source itself adds no options.
    SOURCES.read(source)
    single_core = "-T1" in commands[lean_index + 1:]
    taskset_verified = False
    if "taskset" in commands or "/usr/bin/taskset" in commands:
        taskset_index = commands.index("taskset") if "taskset" in commands else commands.index("/usr/bin/taskset")
        if taskset_index + 2 < len(commands) and commands[taskset_index + 1] == "-c":
            cpus = str(commands[taskset_index + 2])
            taskset_verified = cpus.isdigit() and "," not in cpus and "-" not in cpus
    return {
        "mode": "inherited-frozen-producer",
        "sourceAndCommandHaveNoHeartbeatOverride": True,
        "producerDefaultHeartbeatSelfReport": receipt.get("default_heartbeat"),
        "singleCoreVerified": bool(single_core and taskset_verified),
        "dashT1Present": "-T1" in commands[lean_index + 1:],
        "tasksetSingleCpuVerified": taskset_verified,
        "note": "Legacy artifact inheritance is byte/source/receipt-bound; missing resource controls are not retroactively claimed.",
    }


def snapshot_unified_artifacts(private_build: Path, root: Path, workspace: Path,
                               column_artifact_root: Path,
                               generic_mirrors: list[dict[str, Any]],
                               columns: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    """Copy complete exact-base module bundles into one independent import root."""
    artifact_root = (private_build / "lib" / "lean").resolve()
    column_artifact_root = column_artifact_root.resolve(strict=True)
    result: dict[str, dict[str, Any]] = {}
    origins = [("genuine-query", record) for record in generic_mirrors]
    origins += [("prepared-column", record) for record in columns]
    require(len(origins) == 1032, "unified overlay requires exactly 938+94 frozen artifacts")

    def copy_bytes(source: Path, target: Path, expected_sha: str) -> None:
        temporary: Path | None = None
        digest = hashlib.sha256()
        try:
            with source.open("rb") as src, tempfile.NamedTemporaryFile(
                    dir=target.parent, prefix=target.name + ".", suffix=".tmp",
                    delete=False) as dst:
                temporary = Path(dst.name)
                while True:
                    chunk = src.read(1024 * 1024)
                    if not chunk:
                        break
                    dst.write(chunk)
                    digest.update(chunk)
                dst.flush()
                os.fsync(dst.fileno())
            require(digest.hexdigest() == expected_sha and sha256(temporary) == expected_sha,
                    f"unified bundle copy hash mismatch: {source}")
            os.replace(temporary, target)
            temporary = None
        finally:
            if temporary is not None:
                temporary.unlink(missing_ok=True)
        target_stat, source_stat = target.stat(), source.stat()
        require(target_stat.st_nlink == 1 and
                (target_stat.st_dev, target_stat.st_ino) !=
                (source_stat.st_dev, source_stat.st_ino),
                f"unified snapshot is not an independent byte copy: {target}")

    for kind, origin in origins:
        module = origin["module"]
        require(module not in result and MODULE_RE.fullmatch(module) is not None,
                f"duplicate/invalid unified origin: {module}")
        relative = Path(module.replace(".", "/"))
        source = root / "proof" / relative.with_suffix(".lean")
        origin_root = (workspace / ".lake/build/lib/lean").resolve() \
            if kind == "genuine-query" else column_artifact_root
        origin_primary = origin_root / relative.with_suffix(".olean")
        recorded_origin = Path(origin["artifact"])
        require(recorded_origin == origin_primary and origin_primary.is_file() and
                not origin_primary.is_symlink() and
                origin_primary.parent.resolve() == origin_primary.parent,
                f"origin primary is a symlink or outside exact bound module path: {module}")
        origin_artifact = origin_primary.resolve()
        require(within(origin_artifact, origin_root),
                f"origin primary escapes its bound artifact root: {module}")
        target = artifact_root / relative.with_suffix(".olean")
        origin_sha = sha256(origin_artifact)
        source_sha = sha256(source)
        expected_source_sha = origin["rootSourceSha256"] if kind == "genuine-query" \
            else origin["sourceSha256"]
        require(origin_sha == origin["artifactSha256"] and source_sha == expected_source_sha,
                f"unified origin/source bytes changed: {module}")
        base = origin_artifact.with_suffix("")
        candidates: list[Path] = []
        for candidate in sorted(origin_artifact.parent.iterdir(), key=lambda path: path.name):
            if not candidate.name.startswith(base.name + "."):
                continue
            require(not candidate.is_symlink() and candidate.is_file(),
                    f"origin bundle companion is not a regular file: {candidate}")
            require(PART_RE.search(candidate.name) is None,
                    f"partial origin bundle companion: {candidate}")
            resolved = candidate.resolve()
            require(within(resolved, origin_root),
                    f"origin bundle companion escapes bound root: {candidate}")
            candidates.append(resolved)
        require(origin_artifact in candidates, f"missing origin primary bundle artifact: {module}")
        target.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        require(target.parent.resolve() == target.parent and within(target.parent, artifact_root),
                f"target bundle directory contains a symlink or escapes unified root: {target.parent}")
        expected_names = {path.name for path in candidates}
        for existing in target.parent.iterdir():
            if existing.name.startswith(target.with_suffix("").name + "."):
                require(existing.name in expected_names,
                        f"stale unledgered target bundle companion: {existing}")
        # Companions become visible first; the primary .olean is published last.
        for origin_file in [path for path in candidates if path != origin_artifact] + [origin_artifact]:
            copy_bytes(origin_file, target.parent / origin_file.name, sha256(origin_file))
        after_names: set[str] = set()
        for candidate in origin_artifact.parent.iterdir():
            if candidate.name.startswith(base.name + "."):
                require(not candidate.is_symlink() and candidate.is_file() and
                        PART_RE.search(candidate.name) is None,
                        f"origin bundle changed to a partial/nonregular member: {candidate}")
                after_names.add(candidate.name)
        require(after_names == expected_names,
                f"origin bundle membership changed during snapshot: {module}")
        bundle = artifact_bundle_binding(module, target)
        for item in bundle["files"]:
            origin_file = origin_artifact.parent / item["relativePath"]
            require(origin_file in candidates, f"copy gained an unledgered companion: {origin_file}")
            item["originArtifact"] = str(origin_file)
            item["originArtifactSha256"] = sha256(origin_file)
            require(item["originArtifactSha256"] == item["sha256"],
                    f"origin/snapshot companion digest differs: {origin_file}")
        primary = next(item for item in bundle["files"] if item["relativePath"] == target.name)
        record = {
            "module": module, "kind": kind, "artifact": str(target),
            "artifactSha256": origin_sha, "originArtifact": str(origin_artifact),
            "originArtifactSha256": origin_sha, "source": str(source),
            "sourceSha256": source_sha, "copyStat": primary["statSignature"],
            "artifactBytes": primary["sizeBytes"], "artifactBundle": bundle,
        }
        if kind == "genuine-query":
            record["workspaceSource"] = origin["source"]
        result[module] = record
    return result


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--workspace", type=Path,
                        default=ROOT / ".scratch/non-scalar-main/verify/workspace")
    parser.add_argument("--lean-path-file", type=Path,
                        default=ROOT / ".scratch/non-scalar-environment/lean-path.txt")
    parser.add_argument("--lean-version-file", type=Path,
                        default=ROOT / ".scratch/non-scalar-environment/lean-version.txt")
    parser.add_argument("--column-plan", type=Path,
                        default=ROOT / ".scratch/non-scalar-columns/plan.json")
    parser.add_argument("--column-final-report", type=Path,
                        default=ROOT / ".scratch/non-scalar-columns-final/final-report.json")
    parser.add_argument("--column-shared-receipts", type=Path,
                        default=ROOT / ".scratch/non-scalar-columns-final/shared-receipts.json")
    parser.add_argument("--column-artifact-root", type=Path,
                        default=ROOT / ".scratch/non-scalar-columns-final/olean")
    parser.add_argument("--private-build-root", type=Path,
                        default=ROOT / ".scratch/non-scalar-driver/build")
    parser.add_argument("--generic-source-bindings", type=Path,
                        default=ROOT / ".scratch/non-scalar-environment/generic-source-bindings.json")
    parser.add_argument("--output", type=Path,
                        default=ROOT / ".scratch/non-scalar-environment/manifest.json")
    return parser.parse_args(argv)


def prepare_environment(args: argparse.Namespace) -> dict[str, Any]:
    root = args.root.resolve(strict=True)
    workspace = args.workspace.resolve(strict=True)
    proof = root / "proof"
    require(proof.is_dir(), "missing trusted project proof root")
    lp = args.lean_path_file.resolve(strict=True)
    lv = args.lean_version_file.resolve(strict=True)
    captured = lp.read_text().strip().split(os.pathsep)
    require(captured and len(captured) == len(set(captured)) and
            all(path and Path(path).is_absolute() for path in captured),
            "captured Lake path is empty, relative, or duplicated")
    toolchain_root = Path(captured[-1]).resolve(strict=True)
    require(toolchain_root.name == "lean" and toolchain_root.parent.name == "lib",
            "last captured root is not a Lean lib/lean library root")
    toolchain_install_root = toolchain_root.parent.parent
    workspace_build = (workspace / ".lake/build/lib/lean").resolve(strict=True)
    require(captured[-2] == str(workspace_build), "unexpected workspace artifact rank/path")
    version = lv.read_text().strip()
    require("Lean (version 4.36.0," in version and
            "commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9," in version,
            "unexpected pinned Lean version")
    lakefile, lake_manifest = workspace / "lakefile.toml", workspace / "lake-manifest.json"
    require(sha256(lakefile) == "e75a185a9a618d5446a184c08d36d5fb3db50dc75a8b98486d8cee7b19cd349e" and
            sha256(root / "lakefile.toml") == sha256(lakefile),
            "root/workspace lakefile is not the authenticated pin")
    require(sha256(lake_manifest) == "092dd8b788bf0f0b3bf750c9d2ecfbf0acfc821d536ff72ce07185a094870a3c",
            "workspace manifest is not the authenticated Lake pin")
    if (root / "lake-manifest.json").is_file():
        require(sha256(root / "lake-manifest.json") == sha256(lake_manifest),
                "root/workspace Lake manifests differ")
    external_roots = [{"id": f"capture-{i:02d}", "path": str(path)}
                      for i, path in enumerate(Path(x).resolve(strict=True)
                      for x in captured[:-2] + captured[-1:])]
    print(f"Enumerating and hashing {len(external_roots)} fixed external roots...", flush=True)
    generic, external_modules, total_bytes = [], {}, 0
    for root_record in external_roots:
        root_path = Path(root_record["path"])
        for path in sorted(root_path.rglob("*")):
            if path.is_symlink():
                require(not path.is_file(), f"symlinked artifact not admitted: {path}")
                continue
            if not path.is_file():
                continue
            require(not PART_RE.search(path.name), f"orphan partial artifact: {path}")
            signature = stat_signature(path)
            record = {"id": "g" + canonical_hash({"path": str(path)}),
                      "rootId": root_record["id"], "path": str(path), "bytes": signature[4],
                      "sha256": sha256(path), "stat": list(signature)}
            if path.suffix == ".olean":
                module = ".".join(path.relative_to(root_path).with_suffix("").parts)
                require(MODULE_RE.fullmatch(module) is not None and
                        module != FORBIDDEN_IMPORT and module not in external_modules,
                        f"invalid/ambiguous/forbidden external module: {module}")
                external_modules[module] = str(path)
            generic.append(record)
            total_bytes += signature[4]
        print(f"  {root_record['id']}: cumulative artifacts={len(generic)}", flush=True)
    generic.sort(key=lambda x: x["path"])
    shared_digest = canonical_hash([{"path": x["path"], "sha256": x["sha256"]} for x in generic])

    # Authenticated canonical private column source/artifact records. All source
    # paths are explicitly ROOT/proof and covered by exactly one genuine receipt.
    plan_path = args.column_plan.resolve(strict=True)
    final_path = args.column_final_report.resolve(strict=True)
    shared_receipts_path = args.column_shared_receipts.resolve(strict=True)
    artifact_root = args.column_artifact_root.resolve(strict=True)
    require(shared_receipts_path == ROOT / ".scratch/non-scalar-columns-final/shared-receipts.json" and
            artifact_root == ROOT / ".scratch/non-scalar-columns-final/olean",
            "unexpected prepared columns roots")
    plan, final = read_json(plan_path), read_json(final_path)
    plan_sha, final_sha = sha256(plan_path), sha256(final_path)
    require(plan.get("schema") == "elkies28-global-retained-column-blocks-v1" and
            final.get("status") == "passed" and final.get("coverage") ==
            {"blocks_passed": 93, "blocks_total": 93, "complete": True} and
            final.get("standard_axioms_only") is True and
            final.get("plan_sha256") == plan_sha,
            "invalid canonical plan or final 93-block report")
    receipt_path = Path(final["block_receipts"]).resolve(strict=True)
    require(receipt_path == ROOT / ".scratch/non-scalar-columns-final/block-receipts-all.jsonl",
            "unexpected aggregate receipt file")
    receipts = [json.loads(line) for line in receipt_path.read_text().splitlines() if line.strip()]
    require(len(receipts) == COLUMN_COUNT, "expected 93 block receipts")
    producer_by_name = {}
    for index, receipt in enumerate(receipts):
        name = receipt["block_name"]
        require(name not in producer_by_name, "duplicate column block producer")
        producer_by_name[name] = (index, receipt)
    blocks = plan.get("blocks", [])
    require(len(blocks) == COLUMN_COUNT and
            [(b["name"], b["retained_start"], b["retained_stop"]) for b in blocks] ==
            [(f"R{i:05d}R{min(i+1000,92638):05d}", i, min(i+1000,92638))
             for i in range(0,92638,1000)], "noncanonical column plan")
    require(set(producer_by_name) == {b["name"] for b in blocks},
            "producer block set differs from canonical plan")
    bindings = []

    def add(module, source, artifact, source_sha, artifact_sha, receipt, source_file, index):
        require(source == proof / (module.replace(".", "/") + ".lean") and
                artifact == artifact_root / (module.replace(".", "/") + ".olean"),
                "prepared column module escapes its declared source/output root")
        require(sha256(source) == source_sha and sha256(artifact) == artifact_sha,
                f"prepared column bytes differ: {module}")
        resource_policy = verify_receipt(receipt, module, source, artifact, source_sha, artifact_sha)
        bindings.append({"module": module,
                         "id": "p" + canonical_hash({"module": module, "path": str(artifact)}),
                         "source": str(source), "sourceSha256": source_sha,
                         "artifact": str(artifact), "artifactSha256": artifact_sha,
                         "artifactBytes": artifact.stat().st_size,
                         "producerReceipt": str(source_file),
                         "producerReceiptSha256": sha256(source_file),
                         "producerReceiptIndex": index,
                         "producerResourcePolicy": resource_policy})

    shared = json.loads(shared_receipts_path.read_text())
    require(type(shared) is list, "shared producer receipts must be an array")
    common = "NonScalar.GeneratedColumns.Common"
    common_source = proof / "NonScalar/GeneratedColumns/Common.lean"
    common_record = plan.get("outputs", {}).get("proof/NonScalar/GeneratedColumns/Common.lean")
    require(common_record is not None, "canonical plan lacks Common")
    matches = [(i, r) for i, r in enumerate(shared) if r.get("module") == common]
    require(len(matches) == 1, "expected unique Common receipt")
    index, receipt = matches[0]
    add(common, common_source, artifact_root / "NonScalar/GeneratedColumns/Common.olean",
        common_record["sha256"], receipt["olean_sha256"], receipt, shared_receipts_path, index)
    for block in blocks:
        index, receipt = producer_by_name[block["name"]]
        module = block["module"]
        require(receipt.get("plan_sha256") == plan_sha and
                receipt.get("retained_start") == block["retained_start"] and
                receipt.get("retained_stop") == block["retained_stop"],
                f"producer plan/range mismatch: {module}")
        add(module, root / block["path"],
            artifact_root / (module.replace(".", "/") + ".olean"), block["sha256"],
            receipt["olean_sha256"], receipt, receipt_path, index)
    require(len(bindings) == 94 and len({x["module"] for x in bindings}) == 94,
            "incomplete or duplicate Common/block bindings")

    axiom_path = Path(final["axiom_receipt"]).resolve(strict=True)
    require(axiom_path == ROOT / ".scratch/non-scalar-columns-final/axiom-receipt.json",
            "unexpected producer axiom receipt")
    axiom = read_json(axiom_path)
    require(axiom.get("rc") == 0 and axiom.get("standard_axioms_only") is True and
            axiom.get("timed_out") is False and axiom.get("plan_sha256") == plan_sha and
            sha256(Path(axiom["source"])) == axiom["source_sha256"],
            "invalid producer axiom receipt")
    SOURCES.read(Path(axiom["source"]))
    axiom_commands = axiom.get("command", [])
    require(type(axiom_commands) is list and
            not any(str(token).startswith(("-DmaxHeartbeats", "-DmaxRecDepth"))
                    for token in axiom_commands),
            "producer axiom command overrides heartbeat/recDepth")
    axiom_reports = audit_axiom_log(Path(axiom["source"]), Path(axiom["log"]))
    require(len(axiom_reports) == 13 and
            len({report["leanName"] for report in axiom_reports}) == 13,
            "invalid representative producer axiom report count or uniqueness")
    binding_path = args.generic_source_bindings.resolve(strict=True)
    source_bindings = validate_generic_source_bindings(binding_path, root, workspace)
    private_build = args.private_build_root.resolve()
    unified = snapshot_unified_artifacts(private_build, root, workspace,
                                         args.column_artifact_root,
                                         source_bindings["sourceMirrors"], bindings)
    direct_lean = (toolchain_install_root / "bin" / "lean").resolve(strict=True)
    direct_lean_sha = sha256(direct_lean)
    if root == ROOT:
        require(direct_lean == PRODUCTION_LEAN_EXECUTABLE and
                direct_lean_sha == PRODUCTION_LEAN_SHA256 and
                version == PRODUCTION_LEAN_VERSION,
                "production direct Lean executable digest/version mismatch")
    unified_records = [unified[module] for module in sorted(unified)]
    unified_digest = canonical_hash(unified_records)
    manifest = {
        "schema": ENVIRONMENT_SCHEMA, "repositoryRoot": str(root), "workspace": str(workspace),
        "permittedPrivateBuildRoots": [str(private_build)],
        "capturedLakeEnvironment": {"leanPath": captured,
            "leanPathFile": str(lp), "leanPathFileSha256": sha256(lp),
            "leanVersionFile": str(lv), "leanVersionFileSha256": sha256(lv),
            "leanVersion": version, "elanToolchain": "leanprover/lean4:v4.36.0",
            "leanNumThreads": "1", "leanExecutable": str(direct_lean),
            "leanExecutableSha256": direct_lean_sha},
        "toolchain": {"version": version, "root": str(toolchain_root),
                      "installRoot": str(toolchain_install_root),
                      "libraryRoot": str(toolchain_root),
                      "commit": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9",
                      "executable": str(direct_lean), "executableSha256": direct_lean_sha},
        "workspacePins": {"lakefile": {"path": str(lakefile), "sha256": sha256(lakefile)},
            "manifest": {"path": str(lake_manifest), "sha256": sha256(lake_manifest)}},
        "externalRoots": external_roots, "genericArtifacts": generic,
        "sharedArtifactDigest": shared_digest,
        "projectArtifactRoots": [
            {"id": "unified-overlay", "kind": "frozen-overlay-and-generated-output",
             "path": str(private_build / "lib/lean"), "priority": 0}],
        "unifiedBindings": unified_records, "unifiedBindingDigest": unified_digest,
        "unifiedArtifactRoot": str(private_build / "lib/lean"),
        "preparedColumns": {"policy": "prepared-common-plus-93-blocks", "moduleCount": 94,
            "legacyArtifactRoot": str(artifact_root),
            "modules": bindings, "bindingDigest": canonical_hash(bindings),
            "plan": str(plan_path), "planSha256": plan_sha,
            "finalReport": str(final_path), "finalReportSha256": final_sha,
            "sharedReceipts": str(shared_receipts_path),
            "sharedReceiptsSha256": sha256(shared_receipts_path),
            "blockReceipts": str(receipt_path), "blockReceiptsSha256": sha256(receipt_path),
            "sourceMirrors": verify_column_source_mirrors(root, workspace),
            "axiomEvidence": {"receipt": str(axiom_path), "receiptSha256": sha256(axiom_path),
                "source": axiom["source"], "sourceSha256": sha256(Path(axiom["source"])),
                "log": axiom["log"], "logSha256": sha256(Path(axiom["log"])),
                "representativeReportCount": len(axiom_reports), "reports": axiom_reports,
                "legacyResourcePolicy": {"mode": "inherited-frozen-producer",
                    "producerDefaultHeartbeatSelfReport": axiom.get("default_heartbeat"),
                    "sourceAndCommandHaveNoHeartbeatOverride": True,
                    "singleCoreVerified": False}}},
        "projectSourceMirrors": source_bindings["sourceMirrors"],
        "prepare_environment": {"schema": "elkies28-exclusive-project-preparation-v2-unified-overlay",
            "mode": "authenticated-root-generic-query-source-bindings",
            "artifactPolicy": "unified-frozen-overlay-only",
            "genericSourceBindings": str(binding_path),
            "genericSourceBindingsSha256": sha256(binding_path),
            "genuineQueryReceipts": [{"log": source_bindings["queryLog"],
                "logSha256": source_bindings["queryLogSha256"], "returnCode": 0}],
            "sourceBindingsBeforeAndAfterEqual": True, "externalRootChanges": [],
            "unifiedArtifactRoot": str(private_build / "lib/lean"),
            "unifiedBindingDigest": unified_digest,
            "productionReady": True},
        "driverSha256": DRIVER_SHA256, "preparerSha256": sha256(Path(__file__).resolve()),
    }
    output = args.output.resolve()
    require(output == ROOT / ".scratch/non-scalar-environment/manifest.json" or
            ROOT / ".scratch/non-scalar-driver-tests" in output.parents,
            "preparer output escapes private scope")
    atomic_json(output, manifest)
    return {"output": str(output), "sha256": sha256(output),
        "capturedLeanPathEntries": len(captured), "genericArtifacts": len(generic),
        "genericArtifactBytes": total_bytes, "genericOleanModules": len(external_modules),
        "preparedColumnBindings": len(bindings), "sharedArtifactDigest": shared_digest,
        "boundWorkspaceSources": len(source_bindings["sourceMirrors"]),
        "preparedProducerAxiomReports": len(axiom_reports),
        "unifiedArtifacts": len(unified), "unifiedBindingDigest": unified_digest,
        "productionReady": True}


def main(argv: list[str] | None = None) -> int:
    try:
        summary = prepare_environment(parse_args(argv))
        print(json.dumps(summary, indent=2, sort_keys=True))
        return 0
    except (DriverError, OSError, ValueError, KeyError, TypeError, json.JSONDecodeError) as error:
        print(f"preparer error: {type(error).__name__}: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
