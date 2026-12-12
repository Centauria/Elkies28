# RealTwoTorsionIdeals: result and exact non-claims

## Arithmetic result

For the actual 20×149155 literal K28 weight matrix, each product
\(x_t=\prod_i(a_i+b_i\,\alpha)^{W_{t,i}}\) has a complete principal-ideal
factorization verified from its used literal rows. Full finite-prime weighted
valuations are even and provide an explicit sparse fractional ideal \(J_t\) with

\[
(x_t)=J_t^2.
\]

The arithmetic uses **73924 actually used literal rows**, including 7556 b=0
rows, not a claim that every one of the 149155 rows has been independently
factorized. It checks the full 73927 physical branch union and all 20 integer
entries per branch, including f>=2 and fractional negative valuations.

This is not mere W*CSR modulo 4. Each used row has exact NF norm NN/dn, all norms
and index primes' maximal-ideal branches, full-degree norm cover, a complete
principal ideal HNF equality and exact source-matched raw CSR. All weighted
norm exponents also independently agree with literal NN/dn norm exponents.

## Residual and class conclusion

The component preserves all other/outside and signed half-exponent components.
For the actual verified corpus:

- nonzero other-raw components exist for every selector;
- the full selector valuations are
  `[37274,31370,11582,10226,8838,8302,6306,6326,6678,6122,4874,4970,4634,4530,3870,3666,3262,3206,2918,3026]`, in rawDrops order;
- there are **zero nonzero aggregate outside-family branches** for every t. All such branches were included in the computation before their zero aggregate contribution was obtained.

Therefore the J_t are not presented as bare selector ideals, and the square
relation alone does not identify their classes with the ordinary selector
classes. Their arbitrary-J principal-square/two-torsion input is legitimate, but
`classGroupMk(J_t)=ordinaryPrime(selector_t).classGroupMk` is not proved here.

A rank or divisibility conclusion from these classes additionally needs the
separate compiled injectivity input to the generic Lean bridge. Nothing here
substitutes for hrows/hpi or proves ordinary generation.

**NOT claimed/completed by this component:**

- actual class-number computation or h=2^20;
- ordinary ideal-family generation;
- principal-to-selector class equality, or automatic \(J_t=P_t\);
- Lean global-index instantiation;
- kernel algebraic proof instantiation;
- unit-cover proof or a full unit basis;
- a full two-torsion rank without the separately required injectivity.

No normalized replacement ClassGroup or invented normalized ideal generator is
used. Root sources are actual K28 RootDatum/ordinary exceptional generators, and
the finite ideals are genuine maximal-order maximal ideals.

## Bounded first-version verification, not a new source producer

This first public component intentionally starts with explicitly supplied
literal prepared rows and explicit candidate full/half data. It runs the complete
literal-row principal computation again, rather than trusting a successful old
log. It does not pretend that table regeneration is a whole-source producer.

`--generate-only` only builds GP input and performs exact integer schema/path
checks. It is not a proof or receipt. The default [replay.py](replay.py) command
actually executes native GP and checks all terminal conditions before producing
the generated `RESULT.json` and J-00.tsv through J-19.tsv. Runtime artifacts are
written only to a new private directory explicitly named by the caller.

## Reference replay evidence already independently executed

The full optimized literal-replay implementation used as this public template
was independently reviewed and executed by the lead on the same literal
prepared rows and original candidate tables:

- Native PARI/GP 2.18.1, mingw x86-64/GMP 6.1.2, single-thread engine.
- UTC start: `2026-12-12T00:09:17.847546Z`.
- UTC end: `2026-12-12T00:12:15.343034Z`.
- Command form: `GP -s 512000000 --default parisizemax=1200000000 replay.gp`.
- Native return code: `0`.
- stderr: empty.
- Reported child peak: `1880.0625 MiB`.
- Complete literal loop: 73924 rows; independently recomputed G: 73927 branches.
- Full nonempty G-to-T comparison and all 20 exact 20-integer vectors passed.
- All 20 independent raw mod-4 products and all weighted norm balances passed.
- Every selector carried other-raw residuals; no exact bare selector case occurred.

Private immutable input snapshots, command records, stdout/stderr, receipts and
full hashes are retained in the designated private review location and are not
silently published as repository logs. Template command arguments are changed to
three caller-supplied paths; the actual arithmetic operations are retained.
The public [ReplaySquareIdeals.gp](ReplaySquareIdeals.gp) differs from the
reviewed replay body only by parameterization and comments.

## Fresh run through the public entry point

Before freezing the code for the lead's independent fresh-source test, a separate
run of the public [replay.py](replay.py) command completed with
`all_checks_accepted=true` in its private receipt:

- Native GP return code `0`, and the expected final replay marker present.
- UTC start `2026-12-12T01:14:36.288948Z`, UTC end `2026-12-12T01:17:34.040936Z`;
  native elapsed 177.75 seconds.
- stderr empty, with no non-stack diagnostic; immutable GP source during execution.
- Fresh instantiated source SHA256
  `7417b0bfe2c66e1d880cff27bfb13eeeab6927a8104fda8538431e4aa01c9626`.
- stdout SHA256
  `8d5e332dd6a0d2318ba9756446a1660ac0aa71ae53d7f6929032a6d7a0afd967`,
  matching the lead's earlier full replay output exactly.
- All 73924 used literal rows were recomputed; G and the nonempty source map each
  have 73927 branches. All 20 mod-4 identities and terminal norm/residual checks
  were passed before the completion marker.
- Exact sparse split contains 1371501 nonzero components. Per-t counts are
  `[68702,68485,68629,68611,68441,68700,68599,68553,68690,68457,68503,68605,68620,68450,68675,68694,68524,68544,68622,68397]`.
- Win32 memory counter size 72, with no observer errors:
  peak working-set bytes `1970827264`, peak private/pagefile bytes `2963419136`.

The actual executable, absolute generated-script path and complete receipt are
retained only in the caller-chosen fresh private output directory, not committed
as repository logs. This execution is evidence for the public command itself, not
an alternative mathematical replay algorithm or a new whole-source producer.
An earlier wrapper-only failure forgot to create its empty snapshot file, stopped
before launching GP, and was not counted as an arithmetic result. The corrected
immutable snapshot is what the above accepted public replay executed.

## Review state

No commit is made by this agent. The lead will independently review and run the
public command before committing it. Native replay acceptance requires a fresh
source snapshot, fresh native GP execution, return code zero, the terminal
full-replay marker and no non-stack diagnostic.

The literal W and full raw CSR have independent artifact identities:
`cb51529396f45ec712f9afc59ed7433054179fe4894f2eb711f44fd73489fdda` and
`c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1`.
The preparation stage checks full literal dimensions and EOF, including exactly
149155 CSR records before EOF, and never derives W from unit relations.

See [README.md](README.md) for exact CLI, corpus/cache scope and the full
arithmetic acceptance criteria.

## Lead's independent fresh public-chain acceptance

The lead separately executed the public source-from-raw preparation chain and
individually inspected its receipts. The private main-entry run reported:

- Outer UTC `2026-12-12T01:16:57.960577Z` to `2026-12-12T01:20:13.016795Z`,
  return code `0`.
- Fresh source-labelled rawRoot/root translation output: 92945 columns;
  fresh prepared used literal rows: 73924.
- Native UTC `2026-12-12T01:17:16.532465Z` to `2026-12-12T01:20:11.039612Z`,
  return code `0`, with empty stderr.
- Lead-reported direct peak: `1879.67578125 MiB`.
- stdout SHA256
  `8d5e332dd6a0d2318ba9756446a1660ac0aa71ae53d7f6929032a6d7a0afd967`,
  identical to the previous accepted replay output.
- Exactly 1371501 sparse half-ideal branch components. Every selector has
  nonzero other-raw components and zero nonzero aggregate outside-family branches.

The lead's fresh source-chain instantiated snapshot has reported hash prefix
`a0d...`, distinct from the independently executed source SHA256 `7417...` above.
These are separately recorded instantiated artifacts, not the same source bytes;
agreement of the stdout hash is replay-output agreement, not identical snapshot
bytes.

This acceptance covers fresh RootDatum/label and literal-W/raw-CSR preparation,
followed by the full native literal-row arithmetic replay. The explicit verified
literal-W artifact and explicit candidate-table corpus remain identified inputs
(or caller-generated artifacts); their existence is not silently claimed as a
fresh reproduction of all Lean sources or of the tables from different weight
JSON. The ordinary selector-class implication remains unproved as stated above.

## Explicit from-raw invocation

The single [replay.py](replay.py) entry also accepts
`--from-raw --weights ... --raw-input ... --raw-csr ... --proof-root ...`
together with the explicitly named candidate tables, native GP path and fresh
output directory. It validates the required source paths, writes fresh local
label/prepared subdirectories under that private output, then runs the unchanged
native literal-row/ordinary-branch verifier. The original bounded `--prepared`
entry is retained and is mutually exclusive with `--from-raw`.

The source helper stages do not instantiate class generation, hrows/hpi, kernel
algebraic proofs or a full ordinary two-torsion rank, and they do not turn the
candidate tables into a newly generated whole-source producer. `--generate-only`
performs source preparation/canonicalization only and starts no native GP; it is
never an arithmetic certificate.

## --from-raw argument/preflight check (no GP execution)

After the lead's request for a direct single command, the new `--from-raw`
wrapper was passed through a real source-only preflight using the literal W,
raw relation input, raw CSR and repository proof root. It successfully created
92945 fresh root labels and the 73924 used-row prepared package with all 149155
CSR records checked to EOF and all 2848019 nonzero CSR entries processed.
The four prepared GP artifacts `rows.gp`, `rowcsrs.gp`, `roots.gp` and
`specials.gp` were byte-identical to the previously verified prepared package.

Labels and preparation are written below the caller's fresh private output
folder. The bounded `--prepared ... --generate-only` route still instantiates the
same native checksum. Mixed `--prepared`/`--from-raw` entry modes and missing
arguments are rejected before writing; an unexpected/stale staged directory is
also rejected. `prepare_weighted.py` now accepts `--raw-input` while preserving
`--relation-input` compatibility.

The resulting from-raw instantiated source has SHA256
`35439f5035972510f82370cb2b754f530001431f687ca6362fa5dd39ed85410c`. Its status
is explicitly `PREPARED_NOT_RUN`, with `arithmetic_proved=false` and
`native_GP_started_by_this_preparation=false`; no run receipt or native
arithmetic certificate was issued for this argument/preflight check. In
particular, this preflight is not another accepted native replay or a producer
of candidate tables from all Lean/weight-JSON sources. No additional GP process
was launched for these checks, and the underlying native template is unchanged.
## Lead acceptance of the final `--from-raw` execution

The lead genuinely ran the final public [replay.py](replay.py), using `--from-raw`, explicit literal W/raw input/CSR, the current repository as proof root, the explicitly verified candidate-table corpus, native GP 2.18.1 and a new private output directory. This is fresh preparation followed by full arithmetic replay, not the source-only preflight above.

- Outer UTC `2026-12-12T02:00:56.4877015Z`–`2026-12-12T02:04:09.8435048Z`, outer return code **0**.
- Fresh preparation again produced 92945 source labels and 73924 literal used rows, with exactly 149155 raw CSR records checked to EOF.
- Native GP UTC `2026-12-12T02:01:15.103942Z`–`2026-12-12T02:04:07.919239Z`, return code **0**, elapsed 172.812 seconds.
- Native stderr was empty: SHA256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`. No non-stack diagnostics or observer errors occurred.
- Instantiated native source SHA256: `20aac54ce9b65c3e55e2b2a55745dc366080771532572ace4e840932ef1f71e8`. Final stdout SHA256: `8d5e332dd6a0d2318ba9756446a1660ac0aa71ae53d7f6929032a6d7a0afd967`.
- Direct native-child peak working set `1970032640` bytes (`1878.76953125 MiB`); peak private/pagefile `2962821120` bytes (`2825.56640625 MiB`). These are direct-child, not whole-machine, measurements.
- All 73924 literal-row norms/HNFs, every relevant rational-prime branch including f≥2, all 73927 full 20-integer weighted branch vectors, raw mod-4 and independent NN/dn balance checks passed before the completion marker.
- Exactly 1371501 sparse half-ideal components were emitted only after those checks.

The literal-W input SHA256 is `cb51529396f45ec712f9afc59ed7433054179fe4894f2eb711f44fd73489fdda`; the numerator table is `2cc1ec511aa82086c32fc68e846ed05f12a965a91cdff16ef122ccb0324a4c1a`; and the raw CSR is `c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1`. These identities do not substitute for the exact arithmetic replay.

The accepted execution's private record is `.scratch/k28-real-ideal-public/public-from-raw-20261212-020056-496`, and its full generated `receipt.json` contains the actual GP command `-s 512000000 --default parisizemax=1200000000`, source snapshot identity, UTC and memory samples. Such receipts are not committed. An earlier lead launch used a nonexistent `prepared-v2` candidate path and failed before starting GP with code 2; that attempt is not counted as an arithmetic receipt.

This acceptance covers fresh public preparation and full literal arithmetic from **explicitly supplied** W/raw inputs and the verified candidate corpus. It does not silently claim production of all Lean W exports or tables from an unrelated JSON. Nor does it establish classNumber, ordinary generation, selector-class equality, unit cover, numerical global index in Lean, or the eventual only-`hrows/hpi` kernel connector.

## Final version after the optimizer safety guard

The lead then ran the final source again after adding an explicit rejection of an optimizing Python interpreter and sanitising its child environment. Arithmetic and the pinned GP template were unchanged. With `PYTHONOPTIMIZE=1`, the real `replay.py` returned 1 before GP and printed `RuntimeError: PYTHONOPTIMIZE must not disable certificate assertions`; this is a deliberate safety rejection, not an arithmetic failure. With the flag unset, the same final entry genuinely completed the entire computation:

- Outer UTC `2026-12-12T02:12:40.7898407Z`–`2026-12-12T02:15:54.9470309Z`; return code **0**.
- Native GP UTC `2026-12-12T02:12:59.473819Z`–`2026-12-12T02:15:52.953119Z`; return code **0**, stderr empty, no observer errors.
- Actual GP command arguments include `-s 512000000 --default parisizemax=1200000000`, with the pinned native 2.18.1 executable. The software is single-threaded mingw x86-64/GMP 6.1.2.
- New instantiated GP snapshot SHA256 `f3d828177b7c7a1bbbf5c0e51bb55eb682bbc6a6493cd74f81e90378103ae93b`; output SHA256 `8d5e332dd6a0d2318ba9756446a1660ac0aa71ae53d7f6929032a6d7a0afd967`.
- Every one of the 73924 literal rows was rerun with full principal HNF, NF norm and relevant prime branches; all 73927 full 20-integer weighted records and independent raw/NN-dn balances agree before `WEIGHTED_TABLE_REPLAY_COMPLETE`.
- The final output has exactly 1371501 nonzero sparse half-ideal components. Per-component counts are `[68702,68485,68629,68611,68441,68700,68599,68553,68690,68457,68503,68605,68620,68450,68675,68694,68524,68544,68622,68397]`.
- Each component retains other/raw residuals, with out-of-family nonzero counts 0. The generic square-ideal input is obtained; selector-class identity is not.
- Direct-child peak working set is exactly `1970466816` bytes (`1879.18359375 MiB`), peak private/pagefile exactly `2962190336` bytes (`2824.96484375 MiB`). These are not host-wide maxima.

The exact private output root is `.scratch/k28-real-ideal-public/public-final-20261212-021240-788`, and its `receipt.json` preserves the real executable path, return code, timestamps, command, source hash, stderr and memory observations. No such output JSON/log/cache or executable is committed.

The mandatory source inputs have SHA256:
- W: `cb51529396f45ec712f9afc59ed7433054179fe4894f2eb711f44fd73489fdda`;
- numerator table: `2cc1ec511aa82086c32fc68e846ed05f12a965a91cdff16ef122ccb0324a4c1a`;
- signed raw CSR: `c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1`;
- candidate full table: `3a8f30990da86003ab63a2786501765296916ca710d8fabeb7700c5d64c3dbc6`;
- candidate half table: `896882be7a9245c6bcc65223ca83e04a402247f6d23a62ae264aa534180cbb13`.

A separate (uncommitted) `k28-real-two-torsion-inputs.zip` bundle contains those five files, no logs, and a UTF-8 usage note. Its validated size is 12603256 bytes, SHA256 `ad056710c3dc12099886370601e5269d29d2eb3ff38e8152477d75db7aa91a1c`; `ZipFile.testzip()` returned no corrupt entry. The zip is an input delivery convenience, not a mathematical certificate. The user still needs to run the full native replay.

No actual ordinary class-number value, ordinary generation, final numerical global index in Lean, unit-index/regulator result or integer-kernel equality is asserted here.

## Direct sparse-result package

The emitted J-00.tsv through J-19.tsv tables were separately parsed and compared entry-for-entry against the full half-exponent table checked by the final native GP replay. This independent comparison found zero mismatches across 73927 shared prime branches and 1371501 nonzero components.

The separate uncommitted `k28-sparse-square-ideals.zip` contains those 20 tables and a usage note, not logs or a generated JSON receipt. Bundle size: 7366785 bytes; SHA256: `6032e54caedb7429bb00f899a27ed65560e67e5e19b3bd20a268558f96236b8d`; every ZIP CRC check passed. This is convenient access to the verified sparse data, not an additional proof stage. Its retained other/raw residual components and the outstanding class-family/unit-cover/kernel connections are explicitly NOT YET.
