# KSW relation-matrix certificate for Elkies28

**Status: checked finite mathematical/computational certificate. `MatrixCert` is now instantiated. This is not an unconditional Mordell–Weil upper bound and is not a Lean proof of `rank_elkies28`.**

The remaining input in the KSW class-field argument is quadratic Dedekind GRH. Even after accepting that input, formalizing the full arithmetic chain in Lean remains unfinished, and the reported totally-real ERH source still has three extra literature axioms.

## What was independently checked

1. The fixed KSW cubic model and its monic translate were replayed in m7 of `smx3a2pac`; its full 149,155-row norm audit, 8,225 HNF principal-ideal sample and 106,261 non-index root tests were accepted after a clean replay.
2. In this continuation, all **149,155** retained inputs were checked in PARI/GP, using the maximal order of the translated cubic field. For each $a+b\alpha$, the actual HNF matrix of $(a+b\alpha)$ was compared with the product of degree-one prime ideals raised to their computed valuations. `FullIdeals.log` ends with
   `ALL 149155 exact norm and principal-ideal identities passed in the h-model.`
   The run took 3:34.61, with maximum resident memory 90,652 KiB. Its resource file contains only the two intentional PARI allocation warnings.
3. `matrix_audit_summary.json` and `MatrixAudit.log` record a fresh Python reconstruction from the exported degree-one valuations. It reproduces the stored integer matrix **row by row**, rather than just comparing absolute norms. Recomputing parity and deleting empty columns reproduces all three matrix hashes:
   - integer: `c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1`;
   - unreduced $\mathbb{F}_2$: `d15943f0638304c4d82e92599ba65247b5a10c2645382041561eeb7a431755cd`;
   - reduced $\mathbb F_2$: `d41a44d0126b8b49b4cd8affad9481678c4ce9086adb52f266b424bd523c94f2`.
4. The original factor base has 92,945 degree-one prime ideals. Exactly **307 zero columns** were removed; their smallest underlying prime is **504817**, hence at least the Belabas threshold **200440**. There remain 92,638 columns. Only empty columns were removed, so no nonempty ideal relation was incorrectly truncated.
5. m1's Sage/M4RI computation returned rank **92,618**. Its separate PLUQ computation produced 20 independent right-kernel rows with a packed product zero against all 149,155 input rows.
6. The independently compiled `M4RIRank.c` also returned rank **92,618**, nullity **20**, in 389.485 seconds and 1,701,116 KiB maximum RSS. It constructed 20 free-column-normalized right-kernel vectors and rechecked each against all original CSR rows. See `PackedRank.log`.
7. Fresh standard-library Python, independently of M4RI, checked all 20 coordinator kernel vectors against all input rows and checked their distinct free coordinates. The matrix reconstruction plus this kernel check took 6.974 CPU seconds. The log is `MatrixAudit.log`.
8. The packed C code was first tested against naive Gaussian elimination over $\mathbb{F}_2$ and Sage's classical elimination on edge/full-rank/rectangular examples. M4RI and PLUQ agreed on all controls. The source and its test are `M4RIRank.c` and `TestPackedRank.py`.

The output file reused a control filename during development. Its first eight valuations are the positive control, followed by the full export. The comparison program requires exact equality of repeated control valuations and exact occurrence counts; it does not silently deduplicate them.

## Consequence under quadratic Dedekind GRH

Let $C=\operatorname{Cl}(K_{28})$ and let $S$ be the 149,155 by 92,638 retained relation matrix. Under GRH for the Dedekind zeta functions of $K_{28}$ and all its unramified quadratic extensions, the Belabas–Díaz y Diaz–Friedman explicit formula, with the independently checked $S(200440)>D$, proves that the retained degree-one ideals generate $C/2C$. Denote the resulting surjective quotient map by
$$
\pi : \mathbb{F}_2^{92638} \twoheadrightarrow C/2C.
$$
Each row of $S$ comes from a verified principal ideal, so its row space $R$ is contained in $\ker\pi$. Since the retained ideals generate under quadratic Dedekind GRH, $\pi$ is surjective and
$$
\dim_{\mathbb{F}_2}(C/2C)
= 92638-\dim\ker\pi
\le 92638-\operatorname{rank}(S)
= 92638-92618
= 20.
$$
For a finite abelian group, the 2-torsion and modulo-2 quotient have the same $\mathbb{F}_2$-dimension. Thus $g=\dim_{\mathbb{F}_2}C[2]\le20$. The independently checked Brumer–Kramer specialization then gives
$$
\operatorname{rank}E(\mathbb Q) \le \dim_{\mathbb{F}_2}\operatorname{Sel}_2(E) \le g+u+n = g+8 \le 28.
$$
Together with the previously established lower bound 28, this gives conditional mathematical equality $\operatorname{rank}E(\mathbb Q)=28$. The underlying class-group lower bound $g\ge20$ also makes the conditional class-group conclusion $g=20$.

## What this does not establish

- Without quadratic Dedekind GRH, the small-ideal generation step is **not certified**. Nullity alone never proves generation.
- The new totally-real ERH paper and the entire 1.33M-line source were not independently fully audited. Its three External literature axioms are still outside the required axiom budget, and its Lean 4.36 project was not built. The static-import and statement compatibility checks are not a no-extra-axiom proof.
- Brumer–Kramer was checked through KSW Proposition 3.1 and the independent modern Das–Jha restatement. Direct original-paper access was blocked by a human challenge and was not bypassed.
- Nothing here formalizes the curve's actual Mordell–Weil group, 2-descent, Brumer–Kramer, class field theory, BDF or totally-real Dedekind ERH. No exact `OMA.solution`, `rank_elkies28` proof, new axiom or `native_decide` shortcut was produced.
- No Elkies four-symbol Tate-2 value was computed. The separately accepted m6 result is still only an odd-numerator criterion and finite control data.

The authoritative working notes are `research/elkies28-rank/notes.md`; the target status remains open in the claims ledger until both mathematical and Lean requirements are discharged.


## Persistent payload bundle

`data/` contains the actual payloads rather than only receipts:

- `RelationInteger.csr`, `RelationF2.csr` and `RelationReduced.csr`: the three matrices whose hashes are listed above.
- `Columns.txt`: the 92,945 degree-one ideal labels used before empty-column deletion.
- `RightKernel.txt`: the coordinator's 20 free-column-normalized kernel vectors, with their free coordinates and all-original-row verification records.
- `RelationInput.txt`: all 149,155 four-field relation inputs, byte-identical to `full_rels.txt` in the replay workspace.
- `Valuations.tsv`: all exported nonzero degree-one valuations. It has 2,848,190 records: 2,848,019 full matrix entries plus 171 repeated positive-control entries for the first eight relations. Those repetitions are checked for exact occurrence counts and values.

The file `Payload.sha256` is in this directory's parent. From `data/`, verify it with
`sha256sum -c ../Payload.sha256`. A fresh verification after copying these files reported OK on all seven payloads. `CheckFullRelations.gp` and `ReconstructMatrix.py` preserve the actual replay machinery. The original helper also uses the immutable m1 data/log files for column labels and special-prime identification; the presence of this bundle does not claim a new proof of the field theory or its GRH input.

The GP input basename in the replayed script is `full_rels.txt`, so a rerun from a fresh scratch directory should copy `RelationInput.txt` under that name. Do not append into an existing valuation export: the control rows and full export have deliberately explicit numbering, and the comparison program expects each retained index exactly once in the full phase.

The older `SHA256SUMS` covers the source and log receipts and is used from the repository root, not from inside `FullMatrix/`. It intentionally does not substitute for authenticating the payload bundle.
