# Selected unit-index primes: 17 and 23

`replay.py` continues the genuine two-unit certificate in the adjacent
`UnitSaturation` directory.  A successful run redoes the current signed-matrix
export and exact column-kernel reconstruction, the complete PARI/GP raw-unit
ideal authentication, the existing 2/3 and 5/7/11/13 finite-character proofs,
then a fresh q=1003806481 residue stream for **only 17 and 23**.  Two copies of
the independent higher-q checker are invoked before combining the exclusions.

The mathematical result, once backed by the successful receipts, is only

    gcd(I, 11741730) = 1,  11741730 = 2*3*5*7*11*13*17*23,

where `I` is the finite index of the certified two-generator subgroup in the
units modulo torsion.  This is NOT an exact index, a fundamental-unit certificate,
a regulator, a class-number bound, or an ordinary-presentation index.

## Replay

Use unoptimized CPython 3.12.  No Bash, network service, BNF, JSON manifest,
floating-point class-number estimate, or Python `uv`/M4RI runtime is involved.
The exact archive used for this component is the pre-existing
`.scratch/k28-odd-primary-index/k28-unit-saturation-inputs.zip`, SHA-256
`1465e0ee324d10ccff761e8af33c49841de10920e68411c3c24a5cbc6b5da648`.
Extract only its six named data files into a new input directory.  The additional
row-3 integer column-kernel certificate is supplied separately as shown below.

```powershell
& .venv/Scripts/python.exe -B `
  research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/SelectedPrimes/replay.py `
  --data .scratch/k28-unit-selected-20261212-inputs `
  --row3-certificate .scratch/k28-unit-selected-20261212-inputs/dixon-extra3-windows.cert `
  --gp "$env:TEMP/k28-native-pari2-88c4bcad346a/gp64-readline-2-18-1.exe" `
  --output .scratch/k28-unit-selected-1723-another-root-replay
```

The output directory must be new and private.  Every child command records UTC
start/end, exit code and direct-child peak working set.  A nonempty child stderr
is fatal: a printed GP marker is not a success receipt on its own.  The exact
field polynomial, raw isomorphism `-(theta+k)/c1`, full-branch unit ideals,
literal GP coefficients, canonical weight digest, every finite character and
all projective cases are checked.  The independent higher-q checker also
revalidates the adjacent base-q receipt, which supplies rank two modulo `-1`.

The default does not use the previously built weights.  If explicitly supplied,
`--verified-weights-dir` is a boundary: it skips current-matrix regeneration and
must name a separately authenticated corpus.  The full acceptance run documents
which branch was used.  The weight SHA recorded by both residue streams is
`88fc5090a979c6f6b4b9d127d535f883f0ec71b8719785e20cf88941e93ae114`.

## Independent check and failure boundary

`check_higher_q_receipt.py` independently reconstructs the three finite-field
roots, the raw embeddings, all character powers and all p+1 representatives.
`merge_receipts.py` combines only two successful, independently checked outputs
with disjoint new primes; it never reads a failed root-search as saturation.
The merge step does not replace the full raw-unit replay.

The first q=1003806481 stream did **not** certify p=19: only 19 of its 20
projective representatives passed.  A second full stream at q=1000001617 again
left (1,15) unresolved.  This is not a proof that 19 divides the index.
A direct PARI `nfeltpow/nfeltmul` Kummer-root attempt failed at its 1.2 GB stack
limit while constructing the large raw unit, before any candidate root existed;
it is a failed attempt, not a mathematical impossibility result.

NOT YET: p=19 or other-primary saturation, exact `I`, regulator, actual ordinary
class number, numerical global index in Lean, `hrows`, `hpi`, or integer-kernel
equality.  The unconditional Lean two-rank lower bound in `ShortTwoTorsion` is
separate and does not depend on this unit-index component.
