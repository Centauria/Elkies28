#!/usr/bin/env bash
# Public bounded-character replay.  Nothing here implies an upper index bound,
# I=1, fundamental units, an exact ordinary regulator, or a class number.
set -euo pipefail

# ascend: K28ActualClassNumber (1), checks (2), elkies28-rank (3),
# research (4), workspace root (5). A fifth ancestor is NOT an off-by-one:
# parent zero is K28ActualClassNumber, already counted in the first ascent.
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P) || exit 1
root=$(CDPATH= cd -- "$here/../../../../.." && pwd -P) || exit 1
package="research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex"
python="${K28_PYTHON312:-$root/.venv/Scripts/python.exe}"
[ -f "$root/$package/common.py" ] || { printf 'public source missing under root %s (five physical ascents required)\n' "$root" >&2; exit 2; }
[ -x "$python" ] || { printf 'workspace CPython 3.12 is not executable: %s\n' "$python" >&2; exit 2; }
case "$root" in .scratch|.scratch/*|*/.scratch|*/.scratch/*)
    printf 'public source may not be located inside private .scratch\n' >&2; exit 2;; esac

usage() {
    cat <<'EOF'
Usage:
  [mkdir -p PRIVATE_OUTPUT]
  bash research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/replay.sh --output PRIVATE_OUTPUT [--gp NATIVE_PARI_2_18_1]
  bash research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/replay.sh --public EXISTING_BASE --output NEW_PRIVATE_OUTPUT
  bash research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/replay.sh --self-test

Default fresh-base form: --output is an EXISTING empty PRIVATE directory
(mkdir -p it first). The script creates only new base/, new-characters/, and
verify/ subdirectories. A fresh short-unit base requires --gp or K28_GP.

Optional --public form: --output MUST NOT EXIST. The explicit existing full
base is replayed alongside fresh character searches, with no GP or cached-log
substitution. No pre-existing result is deleted/overwritten; there is no
default base or output. Source layouts and principal-ideal/GP valuation
receipts are independently checked, but no unbounded-unit conclusion follows.
EOF
}

base= output= gp=${K28_GP:-} mode=fresh
while (($#)); do
    case "$1" in
        -h|--help) usage; exit 0;;
        --self-test) mode=selftest; shift;;
        --public) (($# >= 2)) || { printf -- '--public requires an existing base path\n' >&2; exit 2; }; base=$2; shift 2;;
        --output) (($# >= 2)) || { printf -- '--output requires an empty private directory (fresh mode), or a non-existent new path (--public)\n' >&2; exit 2; }; output=$2; shift 2;;
        --gp) (($# >= 2)) || { printf -- '--gp requires a native PARI executable path\n' >&2; exit 2; }; gp=$2; shift 2;;
        *) printf 'unrecognized argument: %s\n\n' "$1" >&2; usage >&2; exit 2;;
    esac
done
cd -- "$root"
if [[ $mode == selftest ]]; then
    [[ -z $base && -z $output ]] || { printf -- '--self-test cannot combine with --public/--output\n' >&2; exit 2; }
    "$python" -B "$package/self_test.py"
    # If set -e is disabled by a surrounding shell, this is still the child's
    # status, not the positional count. Never return a synthetic success code.
    exit $?
fi
[[ -n $output ]] || { printf -- '--output is required; there is no implicit output\n\n' >&2; usage >&2; exit 2; }
[[ -z $base || -z $gp ]] || { printf -- 'do not combine --gp/K28_GP with --public; the existing base is explicit\n' >&2; exit 2; }

if [[ -z $base && -d $output ]]; then
    # Fresh-base semantics call run_game, which obtains a NEW short-output via
    # ShortUnitCertificate/replay.py. Do not create base here: a pre-created
    # empty directory might be accepted as a receipt by a missing-file check.
    # No pipeline or command substitution consumes receipt text.
    "$python" -B -c '
from pathlib import Path
import sys
root = Path(sys.argv[1]).resolve(strict=True)
if not root.is_dir():
    raise SystemExit("--output is not an actual directory")
if any(root.iterdir()):
    raise SystemExit("fresh-base --output must be an EXISTING EMPTY directory; use: mkdir -p PRIVATE_EMPTY")
# The nested new short-output, character-search and report parents are each
# created by the Python components with their own exist_ok=False guards.
' "$output"
else
    "$python" -B -c '
from pathlib import Path
import sys
root = Path(sys.argv[1]).expanduser().resolve()
if root.exists():
    raise SystemExit("--output must not exist (or --public will not be a fresh private run)")
if not root.parent.is_dir():
    raise SystemExit("parent of a --public --output must already exist")
root.mkdir(mode=0o700)
print(root)
' "$output"
fi
baseflag=("--short-output" "$output/base")
[[ -n $base ]] && baseflag=("--public" "$base")
gpflag=()
[[ -n $base || -z $gp ]] || gpflag=("--gp" "$gp")
# WSL Bash path names (/mnt/d/...) must become native Windows paths before the
# Windows .venv Python sees them. wslpath is survival data conversion, not a
# required Linux/native-Python installation. Git-Bash users can pass D:/... and
# C:/... directly. Reject embedded carriage returns and unresolved missing bases
# early; the verifier/source guards independently re-resolve these paths.
python_base() {
    case "$1" in /*)
        command -v wslpath >/dev/null 2>&1 || { printf 'WSL absolute path needs wslpath for Windows .venv: %s\n' "$1" >&2; exit 2; }
        local converted
        converted=$(wslpath -a -w -- "$1") || { printf 'path does not resolve for Windows Python: %s\n' "$1" >&2; exit 2; }
        printf '%s' "${converted%$'\r'}";;
    *) printf '%s' "$1";; esac
}
base=${base:+$(python_base "$base")}
output=$(python_base "$output")
baseflag=("--short-output" "$output/base")
[[ -n $base ]] && baseflag=("--public" "$base")
gpflag=()
[[ -n $base || -z $gp ]] || gpflag=("--gp" "$(python_base "$gp")")
# Argument boundaries are preserved. No previously recorded q result or
# manifest is read. Verification independently replays all new characters.
"$python" -B "$package/run_game.py" --run "$output/new-characters" --output "$output/verify" "${baseflag[@]}" "${gpflag[@]}"
printf 'BOUNDED_SEARCH_REPLAY_RETURNED output=%s; no I-upper/class-number claim\n' "$output"
