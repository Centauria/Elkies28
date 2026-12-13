#!/usr/bin/env python3
"""Replay the bounded public exact-global-index connector, not its missing data."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
subprocess.run(["lake", "build", "K28CyclicIndex"], cwd=ROOT, check=True)
print("EXACT_PRIMITIVE_ROW_BOUND_LEAN_CONNECTOR_RC0")
print("NOT_A_NUMERIC_K28_CARDINAL_CERTIFICATE")
