# Direction C — exact Lean final-gap investigation (Elkies28 upper bound)

**Status: the original target `rank_elkies28` is NOT proved and cannot be proved from
what exists in this environment. This file reports a compiled exact-shaped interface
with the two missing mathematical inputs, the first irreducible gap, and what is and is
not already available. No new `sorry`, `axiom`, `native_decide` or upstream `sorry`
rank theorem is used anywhere below.**

## 1. Artifacts (all in this directory)

| file | what it is |
|---|---|
| `UpperGapInterface.lean` | compiled Lean 4.33.1 file: pinned curve model + `classTorsionRank2` (real `ClassGroup` object) + `structure KSWUpperData` (the missing inputs) + `rank_le`/`rank_eq` and two tightness theorems + `#print axioms` |
| `gap-report.md` | this report |

Reproduce (from this directory, `lean` on `PATH`, `LEAN_PATH` already set by the session):

```sh
lean UpperGapInterface.lean
```

Observed: exit 0, wall clock 2.1 s, max RSS 6.6 GB, and the axiom report is exactly

```
'OMA.Gap.KSWUpperData.rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.Gap.KSWUpperData.rank_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.Gap.KSWUpperData.classTorsionRank2_eq_twenty' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.Gap.KSWUpperData.selmerRank_eq_twentyeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'EllipticCurveRank.WeierstrassCurve.elkies28IsElliptic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

So this is a *conditional reduction*, cleanly axiomatised. It is not a proof of the
target, and `OMA.solution` for the exact target does not exist.

SHA-256: `UpperGapInterface.lean` = `9b8514dd2eb7aad90cc71bb4e8e93b8a59474930eb7e419808b964d3dba31818`
(recompiled exit 0 after the last edit), `gap-report.md` as delivered.

## 2. What the compiled file actually says

Pinned model, `FormalConjectures/Wikipedia/EllipticCurveRank.lean` @
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, target at lines 423–426:

```lean
theorem rank_elkies28 : finrank ℤ elkies28.Point = 28 := by sorry
```

I checked mechanically that the `def elkies28` block in the pinned file and in
`research/elkies28-rank/checks/LowerBoundLocal.lean` are **character-identical after
removing the `_root_.` qualifier and whitespace** (script output: `IDENTICAL ... True`),
and that the pinned `mordell_weil` (line 70) is proved by bare `sorry` — so any proof
that goes through the upstream module's `mordell_weil` carries `sorryAx`. All local
artifacts re-prove Mordell–Weil instead (`WeierstrassCurve.Affine.fg_point_of_numberField`
inside `LowerBoundLocal.lean`).

`classTorsionRank2 K` is a real object, not a free natural number:

```lean
Module.finrank (ZMod 2) (AddSubgroup.torsionBy (Additive (ClassGroup (𝓞 K))) 2)
```

using Mathlib's `ClassGroup` and Mathlib's `AddSubgroup.torsionBy.zmodModule`. The
interface `KSWUpperData` has exactly four substantive fields:

* `cubic : Module.finrank ℚ K = 3` — `K` is the cubic field;
* `descent_le : finrank ℤ E.Point ≤ finrank (ZMod 2) Sel` — 2-descent;
* `selmer_le_class_add_eight : finrank (ZMod 2) Sel ≤ classTorsionRank2 K + 8` — Brumer–Kramer/KSW;
* `class_le_twenty : classTorsionRank2 K ≤ 20` — Bach–Belabas–BDF + relation matrix.

`rank_le` gives `rank ≤ 28`; `rank_eq` adds the already compiled
`28 ≤ finrank ℤ elkies28.Point` (`LowerBoundLocal.lean`, `OMA.solution`);
`classTorsionRank2_eq_twenty` shows the chain is **tight**: the compiled lower bound
forces `g = 20` for every instantiation, so `g ≤ 19` is refutable and no input above can
be weakened. That is the sharpest form the reduction can take.

## 3. What is already available (checked declarations, not assumed)

In `research/elkies28-rank/checks/LowerBoundLocal.lean` (8183 lines, Stoll's
development merged, `import Mathlib` only):

* `WeierstrassCurve.Affine.fg_point_of_numberField : IsAddFG W.Point` — Mordell–Weil
  finiteness, hence `finrank ℤ ·` is a genuine rank (line 4912);
* `μ : Multiplicative W.Point →* W.M`, `μ₀_two_nsmul` and **`ker_μ_eq`** (lines 4059, 4171):
  `ker μ = range (2 • ·)` — the descent map is *injective on `E/2E`*;
* `range_μ_le_selmerGroupA` (line 4801) and `finite_selmerGroupA` (line 4828): the image
  lies in a concretely defined Selmer group which is finite;
* `finite_index_range_nsmulAddMonoidHom_two` (line 4840): `2•E` has finite index.

So a good part of `descent_le` is *mathematically present* in Lean: what is missing is
the T8-assembly (`Nat.card (ModN E 2)` / `ModN.natCard_modN` + `ker_μ_eq` + inclusion in
`Sel_A` ⇒ `finrank ℤ E ≤ finrank (ZMod 2) Sel_A`), not new mathematics. I did **not**
compile that assembly; treat "mechanical" as an assessment, not a result.

In `research/elkies28-rank/formal/` (245 theorems, verified at 3 axioms by
`checks/verify_draft_collection.py`; I confirmed every `sorry`/`native_decide` hit is
inside a doc comment):

* `Elkies28TwoTorsion.lean`: `elk28_no_two_torsion`, `elk28_smul_two_injective` — `E(ℚ)[2] = 0`;
* `mod-two-descent-rank-bound-m2.lean:220`: `finrank ℤ A ≤ n` from a map with kernel
  exactly `2A` — reusable for `descent_le`;
* `ClassCountIndexReduction.lean`: `twoRank`, `card_twoTorsion_eq_pow`,
  `twoSpan`, `exists_char_of_not_generates` (the character criterion that the BDF
  generation argument needs), `twoRank_le_twenty_of_card_lt`;
* `m8-descent-parity-pairing.lean`: parity/Cassels–Tate criteria
  `rank_eq_twenty_eight_of_g_le_twenty_one` and `..._of_g_le_twenty_three`, both taking
  `h_vg : finrank (ZMod 2) V ≤ g + 8` **as a hypothesis**.

## 4. What is not available anywhere here (the answer to the scoped question)

I searched `research/elkies28-rank/formal/`, `.scratch/formal-conjectures/`,
`.scratch/{grh-lean,erh-totally-real}`, `/opt/mathlib` and `/opt/cslib`.
**No reusable upper-bound input with only the three standard axioms exists.**

* Every file in `formal/` states the upper bound as a *hypothesis*: m4's
  `Bounds.upper : finrank ℤ (Affine.Point curve) ≤ 28`, m8's `h_vg ≤ g + 8`. The only
  `finrank ℤ ... ≤` *theorems* are the abstract descent lemma above (needs the descent
  data) and these hypothesis-carrying assemblers.
* `.scratch/formal-conjectures` at the pinned commit: `rank_elkies28` and
  `twentyeight_le_rank_elkies28` and `mordell_weil` are all `:= by sorry`. Nothing to
  reuse but the statement.
* Installed Mathlib 4.33.1 has **no** elliptic-curve Selmer group
  (`Selmer` occurs only in `RingTheory/DedekindDomain/SelmerGroup.lean`,
  `Polynomial/Selmer.lean`, `Polynomial/Morse.lean`; the Dedekind one is the
  valuation/S-unit group, not `Sel₂(E)`), **no** `Brumer`/`Kramer` lemma (0 hits),
  **no** Dedekind-zeta GRH statement (the only `RiemannHypothesis` is for `riemannZeta`,
  `Mathlib/NumberTheory/LSeries/RiemannZeta.lean:185`), **no** Chebotarev, **no**
  explicit formula, **no** zero-free region. `NumberField.dedekindZeta` exists with the
  class-number-formula residue — nothing analytic beyond that.
* `.scratch/erh-totally-real` (`c578e9b`, pinned to **Lean 4.36.0**, this environment is
  4.33.1) is not usable for a three-axiom proof: `external.lean` declares
  `External.averagedColmez`, `External.dkswDyadicUnits`, `External.dasguptaKakde`, and
  the public theorems (`totallyReal_poleRemovedZeta`, …) are stated for the *custom*
  `entireRayHeckeL` — not for Mathlib's `dedekindZeta` — and give one-sided nonvanishing
  for `Re s > 1/2` only. A critical-strip GRH adapter plus an L-function dictionary plus
  a 4.36 build would all be new work, and the three axioms would still be in the
  dependency report.

## 5. The first irreducible gap

**`selmer_le_class_add_eight`: `finrank (ZMod 2) Sel₂(E/ℚ) ≤ classTorsionRank2 K28 + 8`.**

It is irreducible in the strong sense: it is a research theorem (Brumer–Kramer,
Duke Math. J. 44 (1977) Prop. 7.1, as transcribed in KSW arXiv:1606.07178 Prop. 3.1)
which is *not* in Mathlib, *not* in Stoll's development, and *not* in any local file —
and formalizing its proof requires the 2-covering ↔ ideal-class dictionary in
`K28 = ℚ(E[2])`-cubic together with the local analysis of the 12 bad primes
(`u = 2`, `Φ_m = {5,7,11,13}`, `n_3 = 3`, `n = 6`). Everything below it
(`descent_le`) is present or mechanical; everything above it (`rank ≤ 28`) is arithmetic.

Second gap, of comparable difficulty though a different kind:
**`class_le_twenty`**. To state it one needs `K28` itself in Lean; to prove it one needs

1. generation of `Cl(K)/2Cl(K)` by the primary ideals of norm `< 200440` — the
   Bach–Belabas–BDF explicit bound, i.e. a formalized Weil explicit formula plus
   GRH zero-freeness (absent from Mathlib), or an unconditional but far larger factor base;
2. the certified relation matrix turned into a Lean object: each of the 149155 rows a
   principal-ideal identity, and the F₂ nullity bound
   `finrank (ZMod 2) (C/2C) ≤ n − rank S ≤ 20`. The linear algebra is easy; the
   *generation* hypothesis is what makes it a bound, and it is not formalized. The
   m1/coordinator `MatrixCert` is a mathematical finite certificate, not a Lean proof;
3. for the GRH route, the `External` axioms above must be eliminated.

## 6. Precision about what is mathematically established (do not conflate)

* Mathematical, conditional on QGRH + MatrixCert: `r ≤ s ≤ g + 8 ≤ 28`, and with the
  published points `r = 28`. This is a conditional theorem, audited in
  `.ultramath/smx3a2pac/m8/upper-assembly.md` and `m3/results/ERH-KSW-audit.md`.
* Mathematical, unconditional: `r ≥ 28` (independently checked, and compiled in Lean).
* Lean, unconditional, three axioms: `28 ≤ finrank ℤ elkies28.Point`
  (`LowerBoundLocal.lean`), `ker μ = 2•E`, Selmer finiteness, Mordell–Weil.
* Lean, unconditional: the *conditional* reduction in `UpperGapInterface.lean`
  (`KSWUpperData → rank ≤ 28`, and `g = 20` forced).
* Not established anywhere: `rank ≤ 28`; `OMA.solution`; `rank_elkies28`.

## 7. Not checked by me

* Brumer–Kramer's original paper (closed access; I relied on KSW Prop. 3.1's
  transcription, cross-checked in m8).
* The Axiom Math ERH proof (73 pages) and its three literature inputs; I did not build
  the 4.36 projects.
* The 149155-row matrix, the nullity 20 computation and the Belabas interval
  (directions A/B; m1 and coordinator artifacts).
* I did not compile the `descent_le` assembly, the `K28` construction, or any
  `OMA.solution`; and I did not re-run `LowerBoundLocal.lean` (its 41 s / 7.8 GB run and
  axiom log are m1/m5's, not mine).
