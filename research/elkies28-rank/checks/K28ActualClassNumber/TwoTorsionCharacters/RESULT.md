# Result and replay provenance

## Mathematical/computational status

**Positive finite-field character evidence; not an ideal-class certificate.**

For the candidate order `[-1,u3,u4,x_0,...,x_19]`, the exact 36-by-23 matrix over `F2` has:

```text
full rank = 22
unit character-image rank = 2
x-only rank = 20
x rank modulo unit character image = 20
independent candidate indices = [1,2,...,22]
aggregate relation subsets = [[0]]
non-sign aggregate relations = []
```

The one relation is `minus_one`. Every accepted prime is `1 mod 4`, so `-1` is square in those finite fields. This is not a statement that `-1` is globally square, and it does not weaken the 20-dimensional separation modulo the full known square-unit representatives: adding a `-1` factor leaves the character vector unchanged.

The direct third implementation additionally checked:

```text
149155 raw rows * 36 factor characters = 5369580
EXHAUSTIVE_X_PRODUCTS_NONVANISHING = 1048575
EXHAUSTIVE_MOD_LITERAL_UNIT_IMAGE_SEPARATION = 4194300
```

The latter is `(2^20 - 1)*4` comparisons against the full span `{0,u3,u4,u3+u4}` of the two literal unit-character images. Equivalently, no nonempty `F2` combination of the twenty `x_t` is in that unit image. Conditional on the needed full ideal identities, every nonempty product of the corresponding ideals is therefore detected as nonprincipal. These finite-field tests by themselves do not establish those identities or the class semantics.

## Actual moduli and policy

The twelve accepted split primes are:

```text
1000001137 1000001617 1000001773 1000002937
1000003309 1000003621 1000003777 1000003957
1000004449 1000004497 1000004569 1000004857
```

They are `q = 1000001137 + 12*k` at respectively
`k = 0,40,53,150,181,207,220,235,267,277,286,310`. Each has three explicit simple roots and the correct raw maps `z=-(r+k)/c1`, `((c1*z+c2)*z+c3)*z+c4=0`. Each local 3-by-23 rank is 2; cumulative ranks are `2,4,6,...,20,21,22`. The original deterministic policy explicitly bounds `k<=5000` and the corrected canonical producer accepts at most 12 primes, stopping early at rank 22. More coordinates were needed beyond the initial 10-prime plan because the observed rank-2 local images left a unit-modulo-x relation unresolved; this was not a broad/unlabeled scan.

## Successful original producer and second implementation

Canonical private output:

```text
D:\Spaces\Lean\Elkies28\.scratch\k28-two-torsion-characters\full-replay-20261211-1429
```

The parent `replay.py` run exited 0, from UTC `2026-12-11T14:29:25.1419328Z` through `2026-12-11T14:48:40.2117804Z`. All stderr files are empty.

```text
raw-W replay: RC0, 14:29:25.251254Z -- 14:29:28.523184Z
primary:      RC0, 14:29:28.525184Z -- 14:38:57.046530Z
independent:  RC0, 14:38:57.047531Z -- 14:48:40.197064Z
```

Exact commands are in that directory's `commands.json` (`complete=true`), not in this public directory. The complete primary record is `primary-characters.json`, SHA256

```text
a9b37e3b40baf027ac95d40e2fedfe7e62bb1092d657fa777851bcae27467ad1
```

The second implementation independently recomputed all candidate residues at all 12 q, checked complete roots by symmetric coefficient identities, used extended-Euclid nonzero inverses and a separate square-and-multiply implementation, and independently checked the rank, local/global relations, and nonvanishing pivot witnesses. See its private `independent-check.json` and `04-independent-check.stdout.txt`. A preliminary run with a missing accepted-q cap check is superseded by this corrected run; the public replay preserves the enforced cap and additionally checks the accepted count in the independent checker.

## Successful root third/direct implementation

The root-corrected source was reviewed before inclusion here. It is copied as public `check_chars_direct.py` without the historical incorrect field-map expressions. Its true successful receipt is:

```text
D:\Spaces\Lean\Elkies28\.scratch\k28-two-torsion-review\run-20261211-171944-373.txt
D:\Spaces\Lean\Elkies28\.scratch\k28-two-torsion-review\run-20261211-171944-373\02-direct-characters.stdout.txt
```

Both children returned 0:

```text
raw-W: 17:19:44.471901Z -- 17:19:48.515755Z, peak private process RSS 109.65234375 MiB
direct:17:19:48.516754Z -- 17:21:05.004652Z, peak private process RSS 149.73046875 MiB
```

Its exact inputs were `RelationInput.txt`, `RelationInteger.csr`, the literal W export, the native text records under `raw/valuation-auth`, and the above canonical primary as untrusted roots/cross-check input. It printed `DIRECT_RAW_NORM_AND_EULER_CHARACTERS_COMPLETE`, `EXACT_NATIVE_WEIGHTS_LINKED_AND_QUADRATIC_CHARACTERS_COMPLETE`, `CROSSCHECK_PREVIOUS_TWO_INDEPENDENT_RECORDS_EQUAL`, both exhaustive counts above, and `ROOT_DIRECT_F2 rank=22 minus_unit_image_rank=2 x_relative_rank=20`.

The public `replay.py` has a distinct `--mode direct-check --verified-primary PATH` for independently repeating this third check against a declared cached primary. This is an explicit continuation, never a fabricated new producer/independent-residue-run receipt. The README records the actual arguments and requires a new private output path.

## Main-agent replay through the public entrypoint

The lead ran the public `replay.py` after source review in explicit
`--mode direct-check --verified-primary ... --weights ...` mode. It used the
literal primary and W inputs above, the same real raw relation and CSR inputs,
and the freshly rebuilt (residual-degree-strengthened) unit records in
`.scratch/k28-odd-primary-index/unit-norm-final-20261211-164633-504/raw`.
The other arguments are exactly the public README continuation command. Native
CPython 3.12.14 ran with `-B`, `PYTHONOPTIMIZE` removed, and no GP, BNF, uv,
Shell driver or third-party Python dependency.

The exclusive output is
`.scratch/k28-two-torsion-characters-public/main-direct-20261211-173853-787`;
the outer UTC interval is `2026-12-11T17:38:53.9873493Z` through
`2026-12-11T17:40:08.5805101Z`, with exit code 0. The public child stages were:

```text
raw-W: 17:38:54.254532Z -- 17:38:58.024085Z, peak private process RSS 109.4140625 MiB
direct:17:38:58.027084Z -- 17:40:08.557752Z, peak private process RSS 149.67578125 MiB
```

Both stderr files were empty. The direct child independently recomputed
5,369,580 factor characters, the exact 156,523-entry GP/LF-weight binding,
all 1,048,575 nonempty X products and all 4,194,300 unit-image separations,
and again obtained `ROOT_DIRECT_F2 rank=22 minus_unit_image_rank=2
x_relative_rank=20`. The private manifest records
`producer_executed=false`, `independent_residue_checker_executed=false`,
`direct_factorwise_checker_executed=true`, and
`raw_W_CSR_fully_replayed=true`; the old producer and independent-residue
receipts above are not relabelled as having been generated by this run.
The parent guard explicitly rejects Python optimization, and the child
receipt guard also executes with assertions enabled.

Before arithmetic, the lead ran `ast.parse` on every public Python source and
checked the CPython 3.12 interpreter. Only the eight public source/document
files in this component are eligible for the commit; the private JSON records,
logs, raw weights and caches are not committed.

## Literal weight export/authentication

The exported stream is the actual 20-by-149155 `intLane` representation, with entries 0 through 3 and raw selectors

```text
[0,5,11,14,15,16,17,18,20,21,22,24,25,26,27,28,29,30,32,33]
```

Its SHA256 is `cb51529396f45ec712f9afc59ed7433054179fe4894f2eb711f44fd73489fdda`. The successful explicit Lean export used `lean -j1 --run ExportWeights.lean`, returned 0 during UTC `2026-12-11T14:08:36.4955786Z`--`14:11:21.6876700Z`, and printed only the existing `propext`, `Classical.choice`, and `Quot.sound` dependencies for the audited declarations. Private receipts are `.scratch/k28-two-torsion-characters/02-export.command.json` and the corresponding stdout/stderr files. No `native_decide`, custom axiom, whole-library build, or alternate weight normalization was introduced.

Every full replay, including the root direct run, freshly verified `sum_i W[t,i]*rawEntry[i,c] mod 4 = 2` exactly at selector `rawDrops[t]` and 0 elsewhere, for all **92,945** raw columns. This includes 92,638 nonempty and 307 globally empty columns. Signed small examples verify W-times-A orientation. The old 92,618-column mod-2 rank is not used as a substitute.

## Explicit unfinished ideal work

This finite result does not prove actual ideal-class independence. Still required:

1. full original principal ideal valuations of all raw rows over all relevant finite primes, with their true supports (including exceptional/2-adic factors), not merely raw-CSR modulo four;
2. the exact weighted square equation for every intended height-one ideal, `(x_t)=a_t^2`, with matrix/raw orientation and complete factors;
3. the bridge from those `a_t` to the actual ordinary ideal classes and the principality criterion.

Until these are supplied, there is no certified embedding of 20 order-two classes. A possible unit-times-square witness, even if later established, still requires the above full prime-support and height-one square equations before any ordinary class-group conclusion.

Not claimed: an actual numerical class number, `h=n`, `h<2^21`, ordinary generation, full unit basis beyond the stated square-unit conclusion, numerical Lean global index/cardinality, or `rank_elkies28`. No raw inputs, new execution logs, or generated JSON/weight caches are stored in this public directory.
