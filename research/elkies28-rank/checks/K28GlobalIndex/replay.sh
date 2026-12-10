#!/usr/bin/env bash
# Replay the actual signed-matrix mod-two/mod-four arithmetic and minor bound.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
if [[ $# -ne 1 ]]; then
  printf 'usage: %s FRESH_OUTPUT_DIRECTORY\n' "$0" >&2; exit 2
fi
mkdir -- "$1"
out=$(cd -- "$1" && pwd)
exec > >(tee "$out/replay.log") 2>&1
trap 'status=$?; printf "FINAL_EXIT=%s END_UTC=%s\n" "$status" "$(date -u +%FT%TZ)"' EXIT
printf 'START_UTC=%s OUT=%s\n' "$(date -u +%FT%TZ)" "$out"

timed() {
  { printf 'RUN UTC=%s ' "$(date -u +%FT%TZ)"; printf '%q ' "$@"; printf '\n'; } >&2
  local status=0
  /usr/bin/time -v "$@" || status=$?
  printf 'EXIT=%s UTC=%s\n' "$status" "$(date -u +%FT%TZ)" >&2
  return "$status"
}

git -C "$root" rev-parse HEAD
git -C "$root" status --short --untracked-files=no -- "$here" "$root/proof/FullData" \
  "$root/proof/K28SignedSparse.lean" "$root/lean-toolchain" "$root/lake-manifest.json"
uname -a
python3 --version
${CXX:-c++} --version
hashfiles=()
for f in source_matrix.py gf2_frame.py ProduceModFour.cpp verify_mod_two.py verify_mod_four.py \
    ExportSigned.lean HistoricalCandidate.py replay.sh replay_exact_arithmetic.sh SparseUnitReduce.cpp \
    InactivationTape.hpp SelectDyadicMinor.cpp SelectRows.py ExactIndexBound.py; do
  hashfiles+=("$here/$f")
done
for f in lean-toolchain lake-manifest.json proof/FullData/Payload.lean proof/FullData/Projection.lean \
  proof/FullData/Matrix.lean proof/K28SignedSparse.lean proof/K28TwoLocalData.lean \
  proof/KrylovData/Tables/{PivotRow,ResidualRow,InvClass}.lean; do
  hashfiles+=("$root/$f")
done
sha256sum "${hashfiles[@]}"

timed python3 "$here/source_matrix.py" self-test
timed python3 "$here/verify_mod_two.py" --self-test
timed python3 "$here/verify_mod_four.py" --self-test
timed python3 "$here/source_matrix.py" export "$root" "$out/source.sparse"

if [[ -n ${K28_LEAN_EXPORT:-} ]]; then
  printf 'LEAN_EXPORT_ACCEPTED from a separate Lean invocation: %s\n' "$K28_LEAN_EXPORT"
  timed python3 "$here/source_matrix.py" compare "$out/source.sparse" "$K28_LEAN_EXPORT"
  sha256sum "$K28_LEAN_EXPORT"
elif [[ ${K28_ARITHMETIC_ONLY:-0} == 1 ]]; then
  printf 'LEAN_EXPORT_SKIPPED explicitly by K28_ARITHMETIC_ONLY=1\n'
else
  stage="$out/lean"
  mkdir -p -- "$stage/.lake"
  cp -- "$root"/{lakefile.toml,lake-manifest.json,lean-toolchain} "$stage/"
  # Copy because full replay adds checked generated certificate modules below;
  # no generator writes back into the authoritative checkout.
  cp -a -- "$root/proof" "$stage/proof"
  if [[ -d "$root/.lake/packages" ]]; then
    ln -s -- "$root/.lake/packages" "$stage/.lake/packages"
  fi
  printf 'LEAN_STAGE=%s (private root build; accepts any preinstalled pinned dependency cache)\n' "$stage"
  export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
  timed lake -d "$stage" --version
  timed lake -d "$stage" build K28SignedSparse K28OddPrimaryFiniteIndex K28AnalyticClassNumber K28FiniteIndexSaturation
  timed lake -d "$stage" env lean --run "$here/ExportSigned.lean" "$out/lean.sparse"
  timed python3 "$here/source_matrix.py" compare "$out/source.sparse" "$out/lean.sparse"
fi

# The historical CSR is *only* a cross-check, never the definition of A.
if git -C "$root" cat-file -e 6b8a4f9cc71df1c764afb45671acc58a09707fb0 2>/dev/null; then
  git -C "$root" show 6b8a4f9cc71df1c764afb45671acc58a09707fb0:research/elkies28-rank/checks/FullMatrix/data/RelationInteger.csr > "$out/historical.csr"
  timed python3 "$here/HistoricalCandidate.py" "$out/historical.csr" "$out/historical.sparse"
  timed python3 "$here/source_matrix.py" compare "$out/source.sparse" "$out/historical.sparse"
else
  printf 'HISTORICAL_CROSSCHECK_SKIPPED base checkout has no historical commit\n'
fi

drop=(0 5 11 14 15 16 17 18 20 21 22 24 25 26 27 28 29 30 32 33)
if [[ -n ${K28_M4RI_PREFIX:-} ]]; then
  # Optional relocatable SDK, e.g. a private dpkg-deb extraction's usr directory.
  m4ri_dir=${K28_M4RI_LIBDIR:-"$K28_M4RI_PREFIX/lib/$(gcc -dumpmachine)"}
  m4ri_flags=(-isystem "$K28_M4RI_PREFIX/include" -L"$m4ri_dir" -Wl,-rpath,"$m4ri_dir" -lm4ri)
  sha256sum "${m4ri_dir}"/libm4ri*.so*
else
  pkg-config --modversion m4ri
  read -r -a m4ri_flags <<< "$(pkg-config --cflags --libs m4ri)"
fi
timed "${CXX:-c++}" -O3 -Wall -Wextra -std=c++17 "$here/ProduceModFour.cpp" \
  "${m4ri_flags[@]}" -o "$out/produce"
timed python3 "$here/gf2_frame.py" "$root" --krylov-drop > "$out/frame"
timed "$out/produce" "$out/source.sparse" "$out/frame" 1536 "$out/mod4.cert"
timed python3 "$here/verify_mod_two.py" "$out/source.sparse" "$out/frame" --drop "${drop[@]}"
timed python3 "$here/verify_mod_four.py" "$out/source.sparse" "$out/mod4.cert" --free "${drop[@]}"
sha256sum "$out/source.sparse" "$out/frame" "$out/mod4.cert"

# A separate maximal-minor construction also proves full rational rank and
# gives an exact integer upper bound for the still-unknown odd part.
timed bash "$here/replay_exact_arithmetic.sh" "$out/source.sparse" "$out/frame" "$out/minor"
