#!/bin/sh
# Use Git Bash on Windows; the verifier and all arithmetic children are native.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec uv run --no-project python -B "$here/ReplayNativeIndex.py" "$@"
