#!/usr/bin/env python3
"""Candidate-only GF(2) elimination hints from the existing proof's data."""

from pathlib import Path
import argparse
import re
import sys

from source_matrix import COLS, RAW, ROWS, table


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("root", type=Path)
    ap.add_argument("--krylov-drop", action="store_true",
                    help="use the twenty dropped Krylov columns as target selectors")
    args = ap.parse_args()
    proof = args.root / "proof"
    full = proof / "FullData"
    krylov = proof / "KrylovData" / "Tables"
    pivots = table(krylov / "PivotRow.lean", "pivotRowPage", 83418, 64, 18)
    cols = table(krylov / "InvClass.lean", "invClassPage", COLS, 64, 17)
    residual = table(krylov / "ResidualRow.lean", "residualRowPage", 9200, 64, 18)
    keep = table(full / "Projection.lean", "keepCodePage", COLS, 64, 17)
    bits_source = (proof / "K28TwoLocalData.lean").read_text(encoding="utf-8")
    text = bits_source.split("def kernelBits : Fin 20 → Nat := ![", 1)[1].split("]", 1)[0]
    bits = [int(x, 16) for x in re.findall(r"0x[0-9A-Fa-f_]+", text)]
    if len(bits) != 20 or any(x.bit_length() > RAW for x in bits):
        raise ValueError("wrong right-kernel dimensions")
    # Cache bit access as bytes instead of repeatedly shifting a 92k-bit Nat.
    ntable = [x.to_bytes((RAW + 7) // 8, "little") for x in bits]
    if args.krylov_drop:
        free = cols[-20:]
    else:
        free_source = (proof / "K28RightKernelCore.lean").read_text(encoding="utf-8")
        text = free_source.split("def freeCols : Fin 20 → Fin 92638 := ![", 1)[1].split("]", 1)[0]
        free = [int(m) for m in re.findall(r"⟨([0-9]+), by decide⟩", text)]
    if len(free) != 20:
        raise ValueError("wrong free-column count")
    out = sys.stdout
    out.write(f"K28GF2FRAME1 {ROWS} {COLS} {len(pivots)} {len(bits)}\n")
    out.writelines(f"{r} {c}\n" for r, c in zip(pivots, cols))
    out.write(f"{len(residual)}\n")
    out.writelines(f"{r}\n" for r in residual)
    out.write(" ".join(map(str, free)) + "\n")
    out.writelines(f"{sum(((b[j // 8] >> (j % 8)) & 1) << i for i, b in enumerate(ntable))}\n"
                   for j in keep)


if __name__ == "__main__":
    main()
