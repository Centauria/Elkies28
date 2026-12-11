# K28 CRT source and primitive-relation verification

**Bounded scope: the complete 1,381 modular determinant receipts and the exact
CRT reconstruction have been verified, as has the primitive extra-row relation.
This does NOT mean that all modular determinants were independently recomputed.
The literal Lean index integration and the ordinary class number are NOT YET.**

## Complete original receipt run

`VerifyCRT.py` used the independently built native Windows GMP row verifier.
The last verified run started at `2026-12-10T12:45:57.719697Z` and returned
exit 0 at `2026-12-10T12:47:40.066924Z` (job `pwsh-b6b9ab40c7f047ec`).
Its reported checks were:

```text
CURRENT_PLAN_COUNTS lanes=172/172 173/173 172/172 173/173 173/173 172/172 173/173 173/173
CURRENT_RESULT counts=1381/1381 product_bits=27602 bound_bits=27586
  unique_range_reached=true replayed=0 relation_replayed=true
  all_plan_present=true second_replayed=0 actual_missing_or_corrupt=0
BOUNDED_QUOTIENT_HEX=-100000
```

Thus the centered bounded representative is `det(B)/d4 = -0x100000 = -2^20`.
Every planned receipt passed schema, canonical identity, source-config
fingerprint, integer range, prime, inverse-direction and CRT checks. There are
exactly 1,381 (not 1,390) planned residues. The exact integer quotient is only
known after adding the separately verified primitive relation; CRT receipt
text alone is not an independent determinant replay. The count fields
`replayed=0` and `second_replayed=0` are preserved deliberately here.

File identities in `GlobalQuotient.md` pin signed A, the selected 92,638 rows,
the full tall operation tape, row-4 certificate and the two exact Hadamard
bounds. Input SHA-256 values include:

```text
A      64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45
rows   455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f
ops    3e74455a4149990d3ee4c5dcfb6d32f9e6f3d93c42ad251caa8d3cf5f56a8236
cert   83722b0b9f9aea5fa01eef4914209a4ad163d9e75d3181b034c4985d38273ec2
config 119c02f3...a448 (see the existing campaign receipt verifier)
```

## Independently replayed primitive relation

`GlobalWitness.py` is a separately implemented, read-only, arbitrary-precision
Python verifier. The lead actually corrected two Windows argument/input-name
errors in it and reran the full command, rather than accepting a source-only
review. Job `pwsh-53b0fc070dae4368`, `2026-12-10T16:33:26.6510401Z` to
`16:33:52.7277815Z`, elapsed 26.073 s, Native CPython 3.12, exit 0:

```text
PYTHON_EXACT_GLOBAL_ROW4_RELATION original_columns=92638 excluded_rows=1 primitive=1
RELATION -d * A[4] + integer_combination(B rows) = 0
READ_ONLY_VERIFIER=True WSL_INVOCATION=False
```

It rereads the actual signed A, selected row identifiers, full original-row
operation tape and the 9,954 residual coefficient list. Reversing row additions
reconstructs a relation `d4 A4 = integer_combination(B)`. The exact sparse
sums are zero in **all 92,638 original columns**, no second excluded row is
used, and the gcd of all relation coefficients is one. The full tall tape has
82,684 selected pivots and 9,954 residual seeds. This proves the primitive
extra-row input, **not B-saturation or the class number**.

Earlier attempts correctly failed before arithmetic: `pwsh-3f52e53a984140ab`
passed a `Path` to a string path-conversion helper (fixed in `GlobalWitness.py`),
and `pwsh-5463478da65a4af2` found the SHA key `matrix` instead of the defined
`A` key (also fixed). They are not successful replays. No generated receipts,
logs, compiled Python caches or manifest JSON files are committed.

## Mathematical direction and still-missing integration

For `L=span(B) ⊂ span(all A)=R`, the primitive relation and exact CRT quotient
imply that the augmented index `[span(B)+Z A4 : span(B)]` divides
`|det(B)/d4| = 2^20`. Since the augmented row lattice is contained in R,
`Nat.card (OrdinaryCoordinates / R)` divides `2^20`. The existing mod-four and
exact parity rank data should give the reverse divisibility and hence the full
elementary group `(ZMod 2)^20`, with every odd-primary component trivial.
The generic associated theorems are committed separately; the literal Lean
numerical assembly is still NOT YET.

`GlobalQuotient.md` documents this direction and explicitly rules out replacing
it with a conjectured saturation argument. The source hashes, not informal
counts or a new label, determine which artifact and mathematical claim a replay
actually checks. No ordinary generating `hpi`, all-row kernel `hrows`, or
`rank_elkies28` assertion is made.

## Independent determinant replay: NOT YET

Frozen-source FLINT recomputation is separate from the original complete
receipt checks. At the root audit `pwsh-e100937fc22d4dce`,
`PRIMARY_RECEIPTS=1381`, `INDEPENDENT_RECEIPTS=820` and the script refused an
incomplete cross-implementation claim with exit 1. A later frozen-run native
read-only audit reported 838 complete accepted records at `2026-12-10T16:24Z`.
Another distinct freshly generated native Windows run is also in preparation;
counts from **different runs must not be added**. The completed final entire-run
Cross-implementation audit has not been obtained by the lead at the time of
this component commit.

The current review also distinguishes two differently scoped runs and source
hashes: the frozen `/home/centauria/k28-flint-independent-run-20261210ThyO8`
uses `flint_lu.cpp` (`8353d636...c85c`), binary `35d2c01b...4979d`, and exporter
`9c3f1f...`; the other `FlintReplay.py` runs are not evidence for that first
run. Absolute legacy paths appearing in old producer/helper scripts are
historical executions, not newly performed WSL commands. `export_original.cpp`
was repaired to include the repository-local `ExactBlockedDet.cpp` rather than
requiring one private absolute source filename. `FlintReplay.py` and
`native_audit.py` accept read-only native filesystem mirrors. No WSL is invoked
by this component's native verification.

A rejected `IndependentIntDet.cpp` experiment and its tests remain excluded:
small matrices exposed incorrect arithmetic. `PrivateDixon.cpp` and the other
producer search variants are likewise kept out of this verified component until
separately reviewed and rebuilt from their real inputs. Build success of an
experimental C++ file or receipt presence alone is not a determinant certificate.

## Replay inputs and bounded commands

The external full campaign is large and is deliberately not committed as data.
Inputs must be pinned to the hashes above. In an authorized environment with
the campaign root available through a read-only filesystem mirror, use:

```powershell
$K = 'research/elkies28-rank/checks/K28CRT'
$D = '\\wsl.localhost\Ubuntu\home\centauria\k28-index-compute'
$A = '\\wsl.localhost\Ubuntu\home\centauria\k28-bockstein\solve.BHSrpdLi\source.sparse'
python -B "$K/GlobalWitness.py" --verify --matrix $A --rows "$D/v2minor.ids" `
  --ops "$D/inact64.ops" --cert "$D/dixon-extra4-full.cert"
python -B "$K/VerifyCRT.py" --verify --root "$D/quotient-candidate-20261210c" `
  --native-row-verifier "$D/native-row-verify-merged"
```

`--verify` in `GlobalWitness.py` actually executes the exact verifier; it does
not select a no-op flag. `native_audit.py` audits the primary receipts and, if
and only if all independent run receipts exist, compares a separately
recomputed FLINT run. `FlintSmallTests.py` exercises the frozen FLINT binary on
small exact matrices and does not count as full arithmetic replay. There is no
claim that these Windows tools produce a complete fresh determinant set if their
source inputs are absent. Inspecting legacy originals through a UNC filesystem
mirror does not invoke a Linux subsystem.
