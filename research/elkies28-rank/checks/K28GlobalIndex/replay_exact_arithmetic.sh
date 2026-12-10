#!/usr/bin/env bash
# External exact-arithmetic side only; no Lean import, no historical CSR input.
# bash replay_exact_arithmetic.sh AUTHENTICATED_SIGNED_MATRIX KERNEL_FRAME NEW_WORKDIR
# Optional K28_M4RI_PREFIX / K28_M4RI_LIBDIR for a private M4RI installation.
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
if (( $# != 3 )); then
    printf 'usage: %s MATRIX KERNEL_FRAME NEW_WORKDIR\n' "$0" >&2
    exit 2
fi
src=$(cd -- "$(dirname -- "$0")" && pwd)
a=$(realpath -e -- "$1")
frame=$(realpath -e -- "$2")
mkdir -- "$3"
cd -- "$3"
cxx=${CXX:-g++}
flags=(-O3 -std=c++17 -Wall -Wextra)
if [[ -n ${K28_M4RI_PREFIX:-} ]]; then
    if [[ -n ${K28_M4RI_LIBDIR:-} ]]; then
        lib=$K28_M4RI_LIBDIR
    else
        multiarch=$("$cxx" -print-multiarch)
        lib=$K28_M4RI_PREFIX/lib/$multiarch
        [[ -d $lib ]] || lib=$K28_M4RI_PREFIX/lib
    fi
    m4ri=(-isystem "$K28_M4RI_PREFIX/include" -L"$lib" -Wl,-rpath,"$lib" -lm4ri)
else
    settings=$(pkg-config --cflags --libs m4ri)
    read -r -a m4ri <<< "$settings"
fi
"$cxx" "${flags[@]}" "$src/SparseUnitReduce.cpp" -o sparse-unit
"$cxx" "${flags[@]}" "$src/SelectDyadicMinor.cpp" "${m4ri[@]}" -o dyadic-minor
sha256sum -- "$a" "$frame" "$src"/{SparseUnitReduce.cpp,InactivationTape.hpp,SelectDyadicMinor.cpp,SelectRows.py,ExactIndexBound.py,replay_exact_arithmetic.sh} > inputs.sha256

# Quick signed test: row list {0,1,2} gives det=-20; {0,1,3} gives det=-16.
printf '4 3\n2 0 1 1 2\n2 0 1 2 4\n2 1 2 2 6\n3 0 1 1 2 2 8\n' > mini.sparse
printf 'K28GF2FRAME1 4 3 0 2\n0\n1 2\n0\n1\n2\n' > mini.frame
printf 'K28INACT1 4 3\n-1 1\n-1 2\n0 0\n' > mini.inact
printf 'K28ROWS1 4 3 3\n0\n1\n2\n' > mini.good
printf 'K28ROWS1 4 3 3\n0\n1\n3\n' > mini.bad
./sparse-unit mini.sparse --inactivate 1 --replay mini.inact --ops mini.ops >mini.tape.log 2>&1
./dyadic-minor mini.sparse mini.ops mini.frame --select mini.selected >mini.select.log
./dyadic-minor mini.sparse mini.ops mini.frame --replay mini.selected | tee mini.selected.log
./dyadic-minor mini.sparse mini.ops mini.frame --replay mini.good | tee mini.good.log
if ./dyadic-minor mini.sparse mini.ops mini.frame --replay mini.bad >mini.bad.log 2>&1; then
    printf 'incorrect maximal minor passed\n' >&2
    exit 1
fi

# The scored search supplies only coordinates. Regenerate the full row op
# tape with the checked integer replay (never take it from another input).
./sparse-unit "$a" --inactivate 1 --max-score 64 --trace inact.pivots >inact.search.log 2>&1
./sparse-unit "$a" --inactivate 1 --replay inact.pivots --ops inact.ops >inact.replay.log 2>&1
./dyadic-minor "$a" inact.ops "$frame" --select minor.ids | tee minor.select.log
./dyadic-minor "$a" inact.ops "$frame" --replay minor.ids | tee minor.replay.log
v2=$(awk '/^DYADIC_MINOR_VALID / { sub(/^det_v2=/, "", $NF); print $NF }' minor.replay.log)
[[ $v2 =~ ^[0-9]+$ ]]

# Only divisibility (not lattice equivalence) for the row subset. Complete
# rank and its exact determinant valuation were proved above.
python3 "$src/SelectRows.py" "$a" minor.sparse minor.ids --replay | tee subset.log
./sparse-unit minor.sparse --trace minor.pivots --core minor.candidate >minor.search.log 2>&1
./sparse-unit minor.sparse --replay minor.pivots --core minor.core >minor.unit-replay.log 2>&1
cmp -- minor.candidate minor.core
python3 "$src/ExactIndexBound.py" minor.core --scale --v2-at-least "$v2" --out-hex minor-bound.hex | tee bound.log
sha256sum -- inact.pivots inact.ops minor.ids minor.sparse minor.pivots minor.core minor-bound.hex > results.sha256

# The dyadic minor is singular mod 3. Change one genuine row, regenerate the
# unit operations, then ignore the integer producer's rank/entries. The
# independent verifier reads A itself, checks each operation over F₃ and
# performs its own exact dense elimination on the residual block.
sha256sum -- "$src"/{make_ternary_minor.py,VerifyTernaryMinor.cpp,test_verify_ternary.py} >>inputs.sha256
arch=()
if [[ ${K28_NATIVE:-0} == 1 ]]; then arch=(-march=native); fi
"$cxx" "${flags[@]}" "${arch[@]}" "$src/VerifyTernaryMinor.cpp" -o verify-f3
python3 "$src/test_verify_ternary.py" ./verify-f3 | tee ternary.tests.log
python3 "$src/make_ternary_minor.py" minor.ids inact.pivots minor3.ids minor3.pivots
python3 "$src/SelectRows.py" "$a" minor3.sparse minor3.ids --replay | tee ternary.subset.log
./sparse-unit minor3.sparse --inactivate 1 --replay minor3.pivots --ops minor3.ops >ternary.ops.log 2>&1
./verify-f3 "$a" minor3.ids minor3.ops | tee ternary.rank.log
grep -Fx 'LITERAL_GF3_MINOR_NONSINGULAR source_rows=149155 n=92638 sparse_pivots=82684 dense_pivots=9954 det_mod3=1' ternary.rank.log
sha256sum -- minor3.ids minor3.pivots minor3.ops > ternary.sha256
