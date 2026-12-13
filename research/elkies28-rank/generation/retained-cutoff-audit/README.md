# Genuine retained cutoff and bounded pair-replay audit

**Status: exact external source-data audit completed; one bounded 231-pair GP reduction run completed with zero cleared candidates. No new Lean proof, ordinary class generation, surjectivity, nonmembership, rank, or `δ=0` claim is made.**

## 1. Independent literal retained maximum

The bounded streaming producer [audit_retained.py](audit_retained.py) decoded the actual `keepCode: retained → raw` and `invCode: raw → retained-or-92638` decision-tree tables in `proof/FullData/Projection.lean`. It checked their complete inverse/bijection relations on all 92,638 retained and 92,945 raw coordinates, joined every entry of all 465 `rawData` leaves, and parsed the explicitly referenced `Datum` declarations and all 17 `K28Special` constructions. It did not infer raw/retained coordinates from a prime number or a norm residue.

For every ordinary root-labelled row, the producer checked all of:

- the exact raw leaf entry, source root module, raw coordinate, and retained inverse;
- the `Datum` rational prime and its prime/exponent proof labels;
- `h(t)=0 mod p`;
- `(-c1*r-k-t)=0 mod p` (including the sign);
- the original raw polynomial root equation and nonzero leading coefficient modulo `p`.

The result, [retained-audit.json](retained-audit.json), certifies in this exact external sense:

| Quantity | Literal result |
|---|---:|
| Raw / retained / deleted rows | 92,945 / 92,638 / 307 |
| Retained rows: ordinary Datum / explicit Special | 92,621 / 17 |
| **Maximum `Column.rationalPrime` over every retained row** | **1,202,629** |
| Maximum degree-one `absNorm` over retained Datum rows | **1,202,629** |
| Largest `rationalPrime` among the 17 Special rows | 48,463 |
| Retained rows above the old 200,440 threshold | 74,575 |
| Deleted-row minimum rational prime | 504,817 |
| Strict integer limit supplied to the pair replay | **1,202,630** |

Thus **200,440 is not the retained maximum**, and the literal retained-prime cutoff based on `Column.rationalPrime` is 1,202,629. The three exact maximizers are:

| Raw | Retained | Datum | `p` | `translatedRoot` |
|---:|---:|---|---:|---:|
| 92,942 | 92,635 | `Elkies28.K28Z045.datum525` | 1,202,629 | 466,843 |
| 92,943 | 92,636 | `Elkies28.K28Z045.datum526` | 1,202,629 | 1,180,496 |
| 92,944 | 92,637 | `Elkies28.K28Z045.datum527` | 1,202,629 | 757,919 |

They occur in the last raw leaf `proof/raw/K28C464.lean`. The existing `Datum.primeIdeal_absNorm` theorem in `proof/K28RootDatum.lean` gives ordinary degree-one absolute norm exactly `p`; this is not an extrapolated scalar norm bound.

The 17 Special columns are explicitly present in `K28ActualRetainedColumns` and are parsed separately. Only their recorded underlying rational primes are used for the global **below-prime** maximum. The script does **not** invent a translated root or claim that all 17 have degree 1; their `absNormIfDatum` fields are `null`. For the 92,621 root-labelled retained Datums, the degree-one absolute-norm maximum is exactly the stated rational-prime maximum. Consequently the maximum over all genuinely degree-one retained primes is also 1,202,629: a Special prime that is degree one would have absolute norm `p ≤ 48,463`, while the maximum is achieved by a Datum. No unsupported exact norm is assigned to a Special prime of unknown degree.

### Semantic controls and resource behavior

[semantic-controls.json](semantic-controls.json) has 90 actual source joins: 64 deterministic random retained coordinates, 16 random deleted raw coordinates (seed 280125), and explicit initial/final/special/max/example boundaries. Mandatory checks include:

- raw 46,029 → retained 46,025, `K28Q071.datum212`, `p=560827`;
- raw 86,406 → retained 86,182, `K28Z038.datum989`, `p=1110349`;
- raw 0 and the other requested boundary cases via actual Special/Datum dispatch;
- the last three raw rows and all three exact maximizers.

[source-hashes.json](source-hashes.json) pins the read-only proof/source inputs. The final audit returned exit 0 in 26.610 seconds, with `tracemalloc` peak **13,112,605 bytes**. It holds the two packed tables plus one root module and one 200-entry raw leaf at a time, with no norm-matrix reconstruction, Smith form, integer factor search, or GP initialization. Reproduce with:

```powershell
python -B research/elkies28-rank/generation/retained-cutoff-audit/audit_retained.py
```

## 2. `idealfactor` limit requires an input-form qualification

The [local semantics report](idealfactor-semantics.md) preserves the official documentation URL, the missing `gphelp` error, two failed HNF-input guards, and a passing official-style scalar-input control.

The crucial unexpected literal observations are:

```text
# nfinit(x-2), A=idealhnf(nf,12), idealfactor(nf,A,3)
LIM_3_FACTORS=[[2, [2]~, 1, 1, 1], 2; [3, [3]~, 1, 1, 1], 1]

# nfinit(x^3-x-1), A=idealhnf(nf,6), idealfactor(nf,A,3)
LIM_3_FACTORS=[[2, [2, 0, 0]~, 1, 3, 1], 1; [3, [3, 0, 0]~, 1, 3, 1], 1]

# same field, idealfactor(nf,6,3): guard passed
SCALAR_INPUT_LIM_3_FACTORS=Mat([[2, [2, 0, 0]~, 1, 3, 1], 1])
SCALAR_STRICT_LIMIT_CONTROL_PASS p2_included p3_excluded factorback_ideal2
```

Consequently, **the HNF-input run must not be advertised as a verified strict-HNF-limit factorization**. It supplied `lim=1202630`, but every returned factor was also explicitly required to satisfy `p<1202630`, and every prospective complete-factorization candidate required `idealfactorback==J` and exact raw Datum ideal labels. These independent checks—not the third argument alone—protect the candidate guards. No second full run was made after discovering this HNF semantic discrepancy.

## 3. The one actual bounded pair replay

[replay_pairs.py](replay_pairs.py) generated [pairs-retained-cutoff.gp](pairs-retained-cutoff.gp) from the already literal `shortIdeal` encodings in the existing batch source, changing only the new output destination/cutoff and adding exact retained Datum lookup guards. Its source-manifest and proof-file SHA-256 values were checked. The GP prefix checks polynomial/field discriminant transport, exact `(1,theta,eta)` basis coordinates, every short ideal's literal square and ideal norm, and every pair's exact reduction identity `J*alpha=I_i*I_j`.

Actual command and limits are preserved in [out/replay1/command.json](out/replay1/command.json):

```text
wsl.exe -- prlimit --as=2147483648 -- /usr/bin/timeout --signal=TERM --kill-after=10 240 /mnt/d/Spaces/Lean/Elkies28-line1/research/elkies28-rank/tools/pari-wsl/root/usr/bin/gp -f -q /mnt/d/Spaces/Lean/Elkies28-line1/research/elkies28-rank/generation/retained-cutoff-audit/pairs-retained-cutoff.gp
```

Run [result](out/replay1/result.txt):

| Field | Actual result |
|---|---|
| Process return code | 23, explicit expected end-of-traversal marker, **not sufficient by itself** |
| Wall time | 5,000 ms |
| Timeout / address-space limit | 240 s / 2,147,483,648 bytes |
| Number of attempted pairs | **231 / 231** |
| Pairs with `idealfactorback==J` | **0** |
| Degree-one-and-prime-bound guard pass / reject | 223 / 8 (all 231 still fail factorback) |
| Fully retained-labelled candidates | **0** |
| Arithmetic errors / parent timeout | none / false |
| GP script SHA-256 | `8f0c733fe547351658e349e4edf8d0f34363d96bb04897183ba43abf37ea9f05` |

The stdout ends:

```text
RETAINED_CUTOFF_PAIR_COMPLETE attempted=231 cleared=0 labelsChecked=0 FINAL_SUCCESS_MARKER=23
```

All 231 individual [structured outcomes](out/replay1/outcomes.json) are serialized and have status-file SHA-256 guards. Each status contains explicit left/right square checks, literal ideal-norm checks, reduction identity, input cutoff, factorback/result guards, reduced ideal norm, actual `F`, and actual label rows. The run is the 231-pair route using the 22 actual short ideals; no separate new singles replay is reported. Earlier 200,441-limit runs remain historical bounded-BDF searches, not retained-max searches.

For a possible positive, the script demands each exact exponent and compares the returned ideal prime with `idealhnf(nf,p,x-translatedRoot)` before attaching its genuine raw and retained coordinates. The Python materializer then rejoins each selected factor to its actual `Datum`, root source, raw root, translated root, and rational-prime/degree-one norm. **No such candidate arose, so no candidate or `q(C[2])` certificate is asserted.** For the 17 Special columns, the lookup deliberately does not fabricate a Datum root.

No BNF, `bnfisprincipal`, regulator, class-group, GRH certificate, broad root search, or unbounded cofactor completion was used. A nontrivial reduction or a failed factorback does not prove nonprincipality or nonmembership. The delivered result is the exact literal retained-cutoff audit and a precisely delimited bounded negative reduction experiment.

The four audit/source inputs read by the executed GP preparation are hash-preserved under [out/replay1](out/replay1) with `executed-` prefixes. The finalized label file is byte-identical to the replay's label input (92,621 rows). The driver refuses to overwrite the nonempty result directory, preventing accidental rerun.

A separate no-GP checker, [verify_artifacts.py](verify_artifacts.py), returned exit 0. It rehashed **678** source files, compiled all three Python scripts, rechecked the exact maximum and all 231 status hashes, and rejected any fabricated candidate files. Its result is [verification.json](verification.json), with status `ARTIFACT_GUARDS_PASS_NOT_LEAN_PROOF`. Reproduce with:

```powershell
python -B research/elkies28-rank/generation/retained-cutoff-audit/verify_artifacts.py
```
