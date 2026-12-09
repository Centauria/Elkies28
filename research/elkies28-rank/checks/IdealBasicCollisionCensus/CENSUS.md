# LowerBoundLocal / K28Arithmetic collision census (member m2, direction B)

## Scope and verdict

Authoritative inputs are the real files under the requested `VERIFIED_ROOT`, on
`local/elkies28-arithmetic`. No root source, build, index, Git, or log file was
changed by m2. At final validation the branch was clean and HEAD was
`c371d66a633225b302965bf586c5b21228329215`; the authoritative LowerBoundLocal
hash remains the requested one, independent of that external HEAD movement.

**Bounded result:** the real local K28Arithmetic closure has exactly three
full-name collisions with LowerBoundLocal under the documented source census.
They are all in `TauCeti.RingTheory.DedekindDomain.Ideal.Basic`. The projected
lemma is not a fully identical duplicate: its migrated API is more general and
its reduction metadata differs. The coherent migration batch therefore has
three declarations, not a comap-only pair.

This is not a full K28Arithmetic/Audit build and is not a global impossibility
claim. Those remain open here; the mathematical rank work is also untouched.

### Authoritative hashes

| file | SHA-256 |
|---|---|
| `proof/LowerBoundLocal.lean` | `ab0e34bdb22707625852df6de352a8f2c06e28e11d6a9071dbea10b187b54ee7` |
| `proof/TauCeti/RingTheory/DedekindDomain/Ideal/Basic.lean` | `ad0053f6c23ed93bea404ab514b9e04fc26c4db428b58e9b252acbc3a5583fec` |
| `proof/K28Arithmetic.lean` | `992bd2f51d64e7c18fe056ba8f5cc22cd39b8a6a2f737271317fc07c75633804` |
| `proof/K28Arithmetic/Audit.lean` | `6c5b6a1786b184000875a5fbb78b22555f83a0e417b3b060e3d62028f00058e6` |
| `proof/TauCeti/RingTheory/DedekindDomain/SInteger/Basic.lean` | `198f550a03284ee7e18e68f93a1df8f4522fc0d800671430f262d11c03572161` |
| `proof/TauCeti/RingTheory/DedekindDomain/SInteger/Spectrum.lean` | `d869f84264eb7cffc716e347569a4e6bb6c802fce70a337d7054eeb5373a98eb` |

Hashes of the scoped downstream sources are in `source-context.json`; hashes of
LowerBoundLocal and all 95 shortlisted source modules are in
`closure-collisions.json`.

## Collision classification

Here “normalized print equality” means comparison of fresh `pp.all` output after
canonicalizing universe names, stripping whitespace, and, for the constructor,
normalizing only the module-dependent private proof-helper prefix. It is strong
supporting evidence from elaborated terms, not a cross-environment kernel
`isDefEq` command. Raw unmodified logs are retained.

| declaration | LowerBoundLocal | Ideal.Basic | classification and compiler-confirmed details |
|---|---:|---:|---|
| `IsDedekindDomain.HeightOneSpectrum.comapOfNeBot` | 637 | 274 | **Body/type equal modulo alpha/private names.** Both are ordinary `def`s with binders `{B C} [CommRing B] [CommRing C] (ψ) (w) (hne)` and the same three structure fields `w.asIdeal.comap ψ`, `w.isPrime.comap ψ`, `hne`. Normalized full `pp.all` type and body strings match. No `simp`, `defeq`, or `backward_defeq` tag. Axioms on both sides: `propext`, `Quot.sound`. |
| `IsDedekindDomain.HeightOneSpectrum.comapOfNeBot_asIdeal` | 645 | 283 | **Same conclusion after specialization, but changed premises/binder API and metadata.** LowerBoundLocal elaborates `[CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]`; migrated Basic elaborates only the two `CommRing` instances. The latter must not be replaced by the more restrictive signature. Both prove `Eq.refl`; migrated `(rfl)` and old bare `rfl` differ in inferred tags. Both have `simp=true`. LowerBoundLocal has `defeq=true, backward_defeq=true`; migrated Basic has both false. Old specialized call shape and an independent `rfl` example compile against migrated Basic. Lower axioms: `propext`, `Classical.choice`, `Quot.sound`; Basic: `propext`, `Quot.sound`. |
| `IsDedekindDomain.HeightOneSpectrum.eq_maximalIdeal` | 626 | 587 | **Body/type equal modulo alpha names.** Both elaborate `{A} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (P)`, conclude `P = IsDiscreteValuationRing.maximalIdeal A`, and use `HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal P.isMaximal)`. Normalized full type/body strings match. Neither is `simp` nor either defeq tag. Both axiom sets are the three standard axioms. The `_root_` spelling in LowerBoundLocal does not change the fully qualified name. |

The constructor and DVR lemma are `def`/theorem-body duplicates, not merely
similar unqualified spellings. The projection must instead be recorded as a
more-general migrated declaration plus a `defeq`/`backward_defeq` metadata
change. Its common `simp` registration is preserved.

## What is syntactic versus compiler-confirmed

### Source-only census

`closure_collisions.py` builds the import graph from actual `import`, `public
import`, and `private import` lines, resolves real namespaces and `_root_`, and
parses declaration commands after removing comments/strings. Its final run had:

* 9,288 local modules in the K28Arithmetic closure, plus 804 distinct external
  import names (Mathlib/package modules, not declared project collisions);
* 681 syntactically parsed LowerBoundLocal declarations and 95 candidate
  modules after final-identifier filtering;
* exactly the three full-name collisions above;
* RC 0, elapsed 14.97 s (`closure-collisions-run.log`).

`fast_graph.py` found the actual paths below in 1.13 s, RC 0. These are source
census results, not claims about anonymous/compiler-generated declarations,
macro-generated declarations that evade the parser, or exported-private
visibility. No global “there can be no other error” conclusion is based on them.

LowerBoundLocal enters K28Arithmetic through, among other genuine paths:

```
K28Arithmetic → K28OrdinaryClassTransport → K28SmallResidueFactor
  → FactorRingTransport → SelmerUnitClass → DescentToSelmer → LowerBoundLocal

K28Arithmetic → K28OrdinaryClassTransport → K28SmallResidueFactor
  → FactorRingTransport → FieldTransport → K28SelmerAdapter
  → UpperGapUnified → LowerBoundLocal
```

The three direct project importers of LowerBoundLocal are
`DescentToSelmer.lean:1`, `UpperGapUnified.lean:46`, and
`K28KummerArtinBridge.lean:2`; the last is not in the found K28Arithmetic
forward closure. This is import reachability, not a claim that the first two
are its only complex descendants.

Ideal.Basic enters through:

```
K28Arithmetic → OrdinaryMinkowskiGeneration → K28CubicCoverage → BDFAdapter
  → SInteger.ClassGroup → SInteger.Factorization → SInteger.Spectrum
  → SInteger.Basic → Ideal.Basic
```

`SInteger.Basic` is its only direct project importer in the source graph.

Genuine declaration uses found by exact source search:

* `SInteger/Spectrum.lean:145-151` defines `integerPrimeUnder` with
  `comapOfNeBot` and proves its projection with `comapOfNeBot_asIdeal`.
  Lines 154-191 use these in the under/over inverse lemmas and spectrum
  equivalence; lines 255-259 use them in valuation transport.
* `SInteger/Factorization.lean:9` imports Spectrum;
  `SInteger/ClassGroup.lean:11` imports Factorization;
  `BDFAdapter.lean:2`, `K28CubicCoverage.lean:2`, and
  `OrdinaryMinkowskiGeneration.lean:1` continue the real consumer chain.
* LowerBoundLocal itself uses the constructor in
  `exists_valuationOfNeZero_map_eq` (652-683) and
  `dvd_toAdd_valuationOfNeZero_map` (685-696).
* Exact-name search found no explicit downstream occurrence of the DVR
  `HeightOneSpectrum.eq_maximalIdeal` beyond its declarations/documentation.
  This is a text result, not a macro/elaboration impossibility proof. It has no
  simp/defeq tag. Conversely, token search cannot exclude implicit simp or
  dsimp reliance on the projection, which is why the metadata probes matter.

### Fresh Lean 4.36 confirmation

`verify-02` was a new private directory, not a cached replay. Sources were
byte-identical copies. A 92,270-entry complete cached-artifact symlink mirror
was created with 44 artifact entries for every rebuilt target excluded; the
root build entry was removed exactly once from `LEAN_PATH`. Cached inputs and
new outputs are distinguished by `cached-artifacts.tsv`, `source-manifest.json`,
`excluded-artifacts.txt`, status logs, and artifact hashes. All four rebuilt
`.olean` targets are new regular files, not symlinks. Commands used the required
`$HOME/.elan/bin/elan run leanprover/lean4:v4.36.0`, `LEAN_NUM_THREADS=1`, and
D9 `flock` on `.scratch/dk-sw-layer-36/compile.lock`. There were no heartbeat,
recursion, or other resource-limit increases and no added axioms or proof
escapes.

Main runner: **RC 0, 87.93 s wall time**. Individual target results:

| target | RC | Lean elapsed (s) |
|---|---:|---:|
| fresh Ideal.Basic source | 0 | 1.76 |
| fresh LowerBoundLocal source | 0 | 67.89 |
| fresh SInteger.Basic source | 0 | 1.54 |
| fresh SInteger.Spectrum source | 0 | 2.32 |
| Basic `pp.all` signature/axiom probe | 0 | 0.92 |
| LowerBoundLocal `pp.all` signature/axiom probe | 0 | 2.06 |
| actual SInteger use/axiom probe | 0 | 0.99 |
| combined LowerBoundLocal + Ideal.Basic negative control | **1 (expected)** | 1.28 |
| migrated attribute + old-call-shape API probe | 0 | 0.96 |
| LowerBoundLocal attribute probe | 0 | 1.96 |

Supplemental attribute runner: **RC 0, 13.90 s wall time**. The negative is not
mislabeled as a successful combined environment. Its raw error is:

```
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic failed, environment already contains 'IsDedekindDomain.HeightOneSpectrum.comapOfNeBot' from LowerBoundLocal
```

Exactly 13 axiom reports were checked across the three signature/use logs; all
contain only `propext`, `Classical.choice`, and `Quot.sound`. The constructor,
projection, DVR lemma, two LowerBoundLocal dependent theorems, and five real
SInteger declarations were included. Six environment-query lines separately
confirm the attribute table above. `validate_results.py` rechecked all of these
facts, source hashes, expected RCs, the negative error, fresh regular-file
outputs, and forbidden constructs in authored probes: **RC 0, 0.27 s**. Its
result explicitly says bounded audit pass, with both full-build flags false.

Fresh `.olean` SHA-256 values for this run are:

| module | SHA-256 |
|---|---|
| Ideal.Basic | `a5d73db24314789fe2de6b6c62caf572e391cc06004dd7ff3f3cc7ef0bc4f116` |
| LowerBoundLocal | `dd9dfafa95ca9f382cc92bb8bb003d1aba0389cba9170dd6a68dd0babd1f89fe` |
| SInteger.Basic | `6056eca393926aad028c0fdb42de77da4468240ea32332208e690aa3e4b02ac9` |
| SInteger.Spectrum | `561496ff2fa4b91ea6130faa2ad4b8efa43506e47716eea807a24279225777bb` |

The abandoned `verify-01` work is not presented as acceptance evidence. It
records three distinct engineering failures: missing output parent (RC 1,
1.64 s), a fresh-first separate-root dependency lookup failure (RC 1, 0.18 s),
and the converse cached-first root selecting an excluded Basic artifact before
the later fresh root (after unmodified Basic and LowerBoundLocal had separately
compiled). The clean `verify-02` single combined mirror was then run from new
sources and is the only main success run cited above.

## Coherent next batch and remaining blockers

1. In the private repair, add the real import
   `TauCeti.RingTheory.DedekindDomain.Ideal.Basic` to LowerBoundLocal and remove
   as one semantic batch its three duplicates: the constructor, its projection,
   and the DVR maximal-prime lemma. Do not rename or weaken the migrated Basic
   declarations, reinstitute the two old DedekindDomain premises, or delete only
   the displayed first failure. A pair-only deletion predictably leaves
   `eq_maximalIdeal` as another actual same-name declaration.
2. Preserve migrated `@[simp]` behavior but review the intentional loss of old
   inferred `@[defeq]`/`@[backward_defeq]`; do not silently claim metadata
   identity. The fresh real SInteger source consumers and the migrated
   old-call-shape/rfl examples pass, but only the full downstream builds can
   rule out a hidden dsimp reliance in the whole combined environment.
3. Freshly check LowerBoundLocal's three direct consumers and the two genuine
   K28 paths, then private K28Arithmetic and K28Arithmetic/Audit. Those complete
   combined checks, subsequent errors, and the rank theorem itself are the
   remaining engineering/mathematical gaps. This audit did not rerun the
   expensive root `K28Audit.All`.
4. **Observed post-batch blocker, distinct from this census:** after its
   three-declaration candidate, Task A's private K28Arithmetic returned RC 1 in
   13.18 s. Its raw log says import `K28LargeRamifiedFactorCover` failed because
   `Elkies28.FactorRingTransport.factorClassGroupEquiv_K28.eq_1` was already
   present from `K28SmallResidueFactor`. Task A's subsequent fresh standalone
   K28LargeRamifiedFactorCover returned RC 0 in 6.27 s. m2 inspected the actual
   raw log and sources but did not independently recompile that candidate;
   `next-blocker.json` records this boundary and exact hashes. The underlying
   source definition is `FactorRingTransport.lean:75-77`, and the generated
   `eq_1` name demonstrates why the three source-declaration collisions with
   LowerBoundLocal are not an all-K28 compiler-generated collision count.

## Reproduction files

* Census/parsers: `import_census.py`, `closure_collisions.py`, `fast_graph.py`.
* Static outputs: `closure-collisions.json`, `closure-collisions-run.log`,
  `basic-direct-collisions.json`, `fast-graph.json`, `fast-graph-run.log`.
* Clean build setup/runners: `init_verify2.py`, `run_verify2.sh`, `run_more2.sh`.
* Actual probes and raw logs: `verify-02/probes/`, `verify-02/logs/`.
* Signature normalization: `compare_signatures.py`, `signature-comparison.json`.
* Context/checks: `source-context.json`, `next-blocker.json`, `validate_results.py`,
  `validation-result.json`, `validation-run.log`.
