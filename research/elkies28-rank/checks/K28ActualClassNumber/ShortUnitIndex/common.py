"""Shared path and exact-rational input checks for ShortUnitIndex.

This component concerns only genuine short units accepted by the external
valuation checker, followed by finite-field p-saturation calculations. By
itself it computes the bounded character coverage, not the final unit-index
argument. `../FullUnitIndex/RESULT.md` corrects the index orientation and
retains the p exclusions without any `I=1`/regulator interpretation. No class number,
hrows or kernel conclusion is asserted here.
"""
from __future__ import annotations

import hashlib
from fractions import Fraction
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile

# Exact indices: HERE=.../K28ActualClassNumber/ShortUnitIndex.  This differs
# from a file Path: Path(__file__).absolute().parent is the HERE directory.
# BASE=HERE.parents[0],
# RESEARCH=HERE.parents[3], and ROOT=HERE.parents[4].
HERE = Path(__file__).resolve().parent
BASE = HERE.parents[0]
RESEARCH = HERE.parents[3]
ROOT = HERE.parents[4]
EXPECTED_LOCATION = Path("research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex")
if (BASE.name != "K28ActualClassNumber" or RESEARCH.name != "research"
        or HERE.relative_to(ROOT) != EXPECTED_LOCATION):
    raise RuntimeError(
        f"ShortUnitIndex must be located at {EXPECTED_LOCATION}; got {HERE}; "
        "computed ROOT=HERE.parents[4], not the private producer's parents[2]")
SHORT = BASE / "ShortUnitCertificate"
ENGINE = BASE / "UnitSaturation" / "residue_saturation.py"
EXPECTED_OLD = [(2, 3), (5, 7, 11, 13, 29), (17, 19, 23)]
OLD_PRIMES = [p for group in EXPECTED_OLD for p in group]
ARCHIVE = HERE / "input-data.zip"
INPUT_HASHES = {
    "RelationInput.txt": "2cc1ec511aa82086c32fc68e846ed05f12a965a91cdff16ef122ccb0324a4c1a",
    "v2minor.ids": "455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f",
    "inact64.ops": "3e74455a4149990d3ee4c5dcfb6d32f9e6f3d93c42ad251caa8d3cf5f56a8236",
}
EXPANDED_SHA = "d2fb5c3ebc7277c4884c2dd686743413b8e0fdfb229617da1460950afd7c7246"
PAIR_SHA = "cfb68ed5d76201e33bff8b7b3a50fff5f42b358701deaa566b9d2601dde8c476"
GP_SHA = "8815e821f3f4a09248698d8e3eaaeef5a93e6f4199f14e77f2bca2e8a64fdac4"


def require_interpreter() -> None:
    if sys.version_info[:2] != (3, 12) or sys.flags.optimize:
        # Portable launchers may dispatch an explicitly available CPython 3.12.
        import os
        candidate = os.environ.get("K28_PYTHON312", "python3.12" if sys.platform != "win32" else ".venv/Scripts/python.exe")
        if sys.platform == "win32" and not Path(candidate).is_absolute():
            candidate = str(ROOT / candidate)
        command = [candidate, "-B", str(Path(sys.argv[0]).resolve()), *sys.argv[1:]]
        environment = {key:value for key,value in os.environ.items() if key not in ("PYTHONOPTIMIZE", "PYTHONPATH")}
        print(f"REQUIRES_CPYTHON312; dispatching standard Python -B via {candidate}", flush=True)
        raise SystemExit(__import__("subprocess").run(command, check=False, env=environment).returncode)


def sha(path: Path) -> str:
    h = hashlib.sha256()
    path = path.resolve(strict=True)
    if not path.is_file():
        raise RuntimeError(f"required input is not a regular file: {path}")
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def require_source(path: Path) -> Path:
    """Resolve public sources and refuse a missing file with a useful diagnosis."""
    try:
        path = path.resolve(strict=True)
    except FileNotFoundError as error:
        raise FileNotFoundError(f"required public source/input does not exist: {path}") from error
    if not path.is_file():
        raise RuntimeError(f"required public source/input is not a file: {path}")
    if (SHORT not in path.parents and path != HERE / "input-data.zip"
            and path not in (BASE / "RESULT.md", BASE / "UnitSaturation/residue_saturation.py")):
        raise RuntimeError(f"expected a public short-unit source/input, not {path}")
    return path


def input_bytes() -> dict[str, bytes]:
    """Read and bind all three sealed entries, identical to ShortUnitCertificate's zip."""
    try:
        archive_path = ARCHIVE.resolve(strict=True)
        short_archive = require_source(SHORT / "input-data.zip")
        if sha(archive_path) != sha(short_archive):
            raise RuntimeError("ShortUnitIndex/input-data.zip differs from ShortUnitCertificate/input-data.zip")
        result = {}
        with ZipFile(archive_path) as archive:
            if set(archive.namelist()) != set(INPUT_HASHES) or len(archive.namelist()) != 3:
                raise RuntimeError("input-data.zip must contain exactly RelationInput.txt, v2minor.ids, inact64.ops")
            if archive.testzip() is not None:
                raise RuntimeError("input-data.zip failed its CRC test")
            for name, expected in INPUT_HASHES.items():
                raw = archive.read(name)
                if hashlib.sha256(raw).hexdigest() != expected:
                    raise RuntimeError(f"sealed input content changed: {name}")
                result[name] = raw
        return result
    except FileNotFoundError as error:
        raise FileNotFoundError(f"sealed three-file input archive is missing: {archive_path}") from error


def resolve_base(short_output: Path, expanded: Path | None = None) -> tuple[Path, Path]:
    """Use an already obtained base replay; nothing in this package silently creates it."""
    try:
        base = short_output.resolve(strict=True)
    except (FileNotFoundError, OSError) as error:
        raise FileNotFoundError(f"required --short-output/--public base does not exist: {short_output}") from error
    if not base.is_dir():
        raise RuntimeError(f"--short-output/--public is not an existing directory: {base}")
    try:
        expanded_path = (expanded.resolve(strict=True) if expanded is not None else base / "expanded.hex").resolve(strict=True)
    except FileNotFoundError as error:
        raise FileNotFoundError(f"required expanded short-unit weights are missing in the requested base: {base / 'expanded.hex'}") from error
    if not expanded_path.is_file():
        raise RuntimeError(f"missing expanded short-unit weights: {expanded_path}")
    return base, expanded_path


def public_relative(path: Path) -> str:
    """Emit portable public-source names, never private machine-specific manifest paths."""
    path = path.resolve(strict=True)
    try:
        return path.relative_to(ROOT).as_posix()
    except ValueError as error:
        raise RuntimeError(f"public source is outside repository: {path}") from error


def source_files() -> tuple[Path, ...]:
    return (SHORT / "residue_extension.py", SHORT / "compact-source-pair.hex",
            SHORT / "independent_residues.py", SHORT / "RESULT.md", BASE / "RESULT.md",
            ROOT / "proof/K28ActualTwoTorsionShort.lean", ENGINE, ARCHIVE)


def source_digest() -> str:
    """One actual source hash exchanged through a private run, not a fake public manifest."""
    h = hashlib.sha256(b"K28-ShortUnitIndex-source-v1\nSelectAndRun.py\n"
                       + sha(HERE / "SelectAndRun.py").encode("ascii")
                       + b"\nVerifyBoundedSaturation.py\n"
                       + sha(HERE / "VerifyBoundedSaturation.py").encode("ascii")
                       + b"\ncommon.py\n" + sha(HERE / "common.py").encode("ascii") + b"\n")
    for name, raw in input_bytes().items():
        h.update(name.encode("ascii") + b"\n" + hashlib.sha256(raw).digest())
    for path in source_files():
        h.update(public_relative(path).encode("ascii") + b"\n")
        h.update(sha(path).encode("ascii") + b"\n")
    return h.hexdigest()


def prerequisites(bound: int | None = 151) -> dict[str, object]:
    """Read exact analytic and subgroup endpoints.

`upper` is HU/(N*L), an UPPER bound on the class multiplier divided by unit
index, not an upper bound on the unit index. The integer `bound` is solely
the optional finite-field search cutoff, never a proved index ceiling.
"""
    text = require_source(SHORT.parent / "RESULT.md").read_text(encoding="utf-8")
    ms = re.findall(r"\bU0\s\s*=\s*\n\s*(\d+)/(\d+)", text, flags=re.MULTILINE)
    if len(ms) != 1:
        raise ValueError(f"expected one explicit exact hR upper endpoint, got {len(ms)}")
    hn, hd = int(ms[0][0]), int(ms[0][1])
    ls = re.findall(r"\bL0\s*=\s*\n\s*(\d+)/200000", text)
    if len(ls) != 1 or int(ls[0]) != 1671896245366716090544228399203682347263263537061705964124724762752894803:
        raise ValueError("expected one explicit exact documented hR lower endpoint")
    ln = int(ls[0])
    short_text = require_source(SHORT / "RESULT.md").read_text(encoding="utf-8")
    ms = re.findall(r"subgroup_regulator` has absolute enclosure\s*\n\s*`\[(\d+),(\d+)\]\*2\^(\d+)", short_text)
    if len(ms) != 1:
        raise ValueError("no unique consolidated exact subgroup log determinant interval")
    a, b, shift = map(int, ms[0])
    if not (0 < a < b and shift >= 0):
        raise ValueError("invalid exact subgroup-log-determinant interval")
    lo, hi = a << shift, b << shift
    hdiv = 1 << 20
    upper = Fraction(hn, hd * hdiv * lo)
    numerical = upper.numerator // upper.denominator
    if numerical != 151 or (bound is not None and bound != numerical):
        raise ValueError(f"the ratio floor is {numerical}; the optional search cutoff must be exactly {numerical}, not {bound}")
    theorem = ROOT / "proof/K28ActualTwoTorsionShort.lean"
    theorem_text = theorem.resolve(strict=True).read_text(encoding="utf-8")
    if ("theorem twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber" not in theorem_text
            or "2 ^ 20 ∣ NumberField.classNumber K28Cubic.K" not in theorem_text):
        raise ValueError("the existing exact actual-class-number two-power divisor declaration is absent")
    return {"subgroup_log_determinant_L": str(lo), "subgroup_log_determinant_U": str(hi),
            "log_determinant_shift": shift, "hr_upper_num": str(hn), "hr_upper_den": str(hd),
            "hr_lower_num": str(ln), "hr_lower_den": "200000", "actual_h_divisor": hdiv, "multiplier_index_strict_ratio_upper": str(upper),
            "multiplier_index_ratio_floor": numerical,
            "bounded_character_search_target": bound,
            "scope": "external genuine short units plus p saturation; no fundamental-unit, regulator, or class-number claim"}


def private_path(out: Path, run: Path, relative: Path) -> Path:
    """Resolve a receipt only within its run, rejecting absolute and traversing records."""
    if relative.is_absolute() or ".." in relative.parts:
        raise RuntimeError(f"invalid nonportable run receipt path: {relative}")
    target = (run / relative).resolve(strict=True)
    if not target.is_relative_to(run):
        raise RuntimeError(f"receipt escapes its run directory: {relative}")
    return target


def store_json(path: Path, value: dict) -> None:
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")


def replay_base_full(short_output: Path, gp: Path | None = None) -> int:
    """Run the public full base replay, with optional native Python 3.12 dispatch.

    The normal entry point is ``.venv/Scripts/python.exe -B run_game.py ...``.
    On POSIX, os.environ['K28_PYTHON312'] may name an available Python 3.12;
    K28_GP supplies the native PARI/GP executable. This explicit fallback is
    a convenience, not an assumed successful installed interpreter or wrapper.
    """
    require_interpreter()
    import os
    import subprocess
    gp_argument = gp if gp is not None else os.environ.get("K28_GP")
    if gp_argument is None:
        raise RuntimeError("full base replay needs --gp PATH or K28_GP=native PARI/GP 2.18.1")
    gp_path = Path(gp_argument).resolve(strict=True)
    if not gp_path.is_file():
        raise RuntimeError(f"PARI/GP is not a file: {gp_path}")
    # BASE (HERE.parents[0]) is K28ActualClassNumber, so SHORT is the sibling
    # ShortUnitCertificate. Resolve that actual public driver; do not assume a
    # nonexistent driver inside this package or an implicit cached base answer.
    short_replay = SHORT / "replay.py"
    if not short_replay.is_file():
        raise FileNotFoundError(short_replay)
    # Composition, not source rewriting of the audited base replay.
    command = [sys.executable, "-B", str(short_replay), "--gp", str(gp_path), "--output", str(short_output)]
    environment = {key:value for key,value in os.environ.items() if key not in ("PYTHONOPTIMIZE", "PYTHONPATH")}
    print("RUNNING_FULL_PUBLIC_SHORT_UNIT_CERTIFICATE; this may take minutes and may accept cached Lean imports", flush=True)
    rc = subprocess.run(command, check=False, env=environment).returncode
    if rc != 0:
        raise RuntimeError(f"full base ShortUnitCertificate replay failed with return code {rc}; no unit/class conclusion")
    return rc
