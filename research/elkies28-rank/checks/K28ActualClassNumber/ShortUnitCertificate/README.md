# Short signed-unit pair

Defined over the literal `RelationInput.txt` source rows and the actual
`FullData.A` signed sparse matrix. This component constructs two nonzero field
units by explicit compact signed weights, not arbitrary integral curve points.

`short.hex` is the compressed pair: 96 initial external rows and 9954 surviving
inner rows, all numbered in original 149155-row order. `compact-source-pair.hex`
is the textual form of this data. It is part of the witness, not a conjectured
regulator or fundamental system.

## Verification

`produce.py` only expands the signed inactivation tape and generates an input
bundle. `check_matrix.py` replays the tape and checks every one of 92638 column
sums, all 149155 rows, and 2848019 nonzeros independently. `certify.gp` uses the
actual maximal order, proven proven-factor principal-ideal HNFs, and all prime
branches above every norm and index denominator. It checks fractional field
norm identities and zero total valuation at every finite place. The units are
not the arbitrary field elements from a single ideal principalization.

`log_rank.py` uses 800-bit dyadic rational root isolations and a strengthened
`atanh` truncation tail to enclose all four independent first-coordinate logs
and their two-by-two determinant strictly away from zero. It explicitly sets
the precision in `log_bounds`' own function globals and checks those settings.
This proves logarithmic rank two, not that these units saturate the full
Dirichlet unit lattice.

`independent_check.py` reads the finite-place receipt, then recomputes the six
products at three independently authenticated raw residue coordinates. It
checks each product is nonzero, norm 1, and not the rational unit 1. This is only
a cross-check; principal-ideal HNF data are the unit proof.

`residue_extension.py` supplies the original exact finite-field nonpower engine
with this pair's canonical, independently hashed weight stream. It uses three
split primes `q=1000001137`, `1003242241`, `1003806481`, with respective tested
index primes `[2,3]`, `[5,7,11,13,29]`, and `[17,19,23]`. All projective
nonzero classes, including both odd-primary torsion twists, are checked.
`independent_residues.py` independently reconstructs the compact tape, all
source-weight products and every character and verifies that these belong to
the same exact unit-pair receipt. The bounded conclusion is
`gcd(I,6469693230)=1` for the unknown index `I` of this rank-two subgroup in
the full Dirichlet unit lattice, not that the subgroup is fully saturated.

## Replay

The accompanying `input-data.zip` contains the reviewed literal
`RelationInput.txt`, `v2minor.ids`, and `inact64.ops`. It is also possible to
pass a separately delivered zip with exactly these three files via `--data`.
Provide native PARI/GP 2.18.1 and a new private output directory:

```powershell
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitCertificate/replay.py --gp <native-gp.exe> --output <fresh-output-directory>
```

Python 3.12, standard library only. The driver runs the actual Lean signed
matrix export, independent decoded comparison, pair expansion, exact matrix
column authentication, PARI finite-place proof, exact dyadic logarithmic-rank
check, three finite-field nonpower runs, and an independent compact-source
review of every one of those runs. Standard Python is the only replay driver;
no shell wrapper exists or is needed.
It writes all receipts and arithmetic output into the new output directory.
Nothing class-certificate related is inferred from `bnfinit`/`bnfcertify`.

## Boundary / NOT YET

The pair is a candidate unit plane, not a proven fundamental system. No exact
full-unit index, true regulator, ordinary class number, full odd-primary
presentation or hrows/hpi-free kernel theorem follows. Earlier low-precision
geometric-product logs included zeros and did not certify this pair. A separate
private copying-scale error in diagnostic scripts was corrected; the accepted
800-bit stage now proves the actual two-unit logarithmic rank without relying
on those approximate products.
