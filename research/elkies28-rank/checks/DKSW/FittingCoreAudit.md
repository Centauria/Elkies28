# J: actual Fitting/local-core audit (DKSW, arXiv:2310.16399v1)

## Verdict and scope

I did **not** prove a general dyadic Fitting membership, Theorem 1.2, or
`DKSWDyadicUnits`. In the retained source, both apparently alternative
Fitting routes stop at a genuine arithmetic input. The first unresolved arrow
on the determinant route is **`KernelWordDivisibility`**, not the construction
of presenting bases or a determinant. On the Generalized-Ribet route the
missing global input begins with **`StabilizedGlobalInput`** together with its
ordinary and irreducibility provisions, plus the cusp congruence/Hecke data.
No constructor for that global interpolation package occurs in the retained
source or `research` tree. This is a source-snapshot existence audit, not a
claim that the mathematics is unprovable.

The compiled transport boundary was checked under the required Lean 4.36.0:
`CoreAudit.log` shows standard axioms only for
`dyadic_idelic_annihilation`, `dyadic_idelic_character_annihilation`,
`exists_layer_ray_minus_injection`, `localizedAnnihilation_of_layer_cone`, and
`apply_eq_zero_of_one_tmul_eq_zero`. These theorems consume annihilation; they
do not create it. No outside module was built and no cache was regenerated.

All unqualified paths below are in `.scratch/dk-sw-layer-36/source/lean/`.
Statements in modules without a required-layer `.olean` were read as source,
not treated as compiled evidence.

## 1. Determinant/base-change route: the exact remaining proposition

* `New/Congruences/FirstOrder/RitterWeissStageScalarCaller.lean:101-111`
  defines an actual arithmetic-kernel determinant and proves
  `layerKernelDeterminant_fitting : GeneratesFitting A (A ⊗ receiverCone) δ`.
  This is a presentation/determinant computation.
* The same file, lines 118-134, separately defines `KernelWordDivisibility`
  and takes `hdiv : KernelWordDivisibility` in
  `localizedAnnihilation_of_kernelDeterminant`. The proposition says that for
  every admissible smoothed integral word, the chosen determinant divides
  `algebraMap ℤ[G] A word(θ)`. Generating the Fitting ideal by `δ` does not
  prove this divisibility.
* `New/Congruences/FirstOrder/RitterWeissArchJoinMinus.lean:153-162` identifies
  that divisibility with membership in
  `Fitt(A ⊗ Nabla(unmarked)) * (2)^r`. Lines 191-219 package the exact
  `kernelWordDivisibility_iff_unmarked` equivalence. Its module header,
  lines 20-28, explicitly states that this is the unmarked-real-place Ribet
  inclusion and that it is **NOT proved here**.
* `New/Congruences/BrumerStark/LayerGroupRingIndex.lean:3765-3805`,
  `dyadic_fitt_markedEmpty_eq_span_of_le`, takes `hle : fitt ≤ span θ` and uses
  the analytic length comparison to turn inclusion into equality. It cannot
  supply `hle`; the analytic class-number formula and character nonvanishing
  are the reverse-index/equality side, not the Ribet upper inclusion.

A retained-source/research exact search (`SourceSearchEvidence.txt`) finds
`KernelWordDivisibility` only at its definition, its equivalence, consumers,
and the split-place case. There is no general producer. The comment in
`DyadicWordNonvanishing.lean:38` advertising
`kernelWordDivisibility_of_character_word_count` is stale: that declaration
does not occur anywhere in the searched Lean sources. The actual results in
that file prove supported-character **nonvanishing**. Nonvanishing of a scalar
is not divisibility by a Fitting determinant and cannot fill the displayed
membership.

### What the class-formation work does settle

`RitterWeissFundamentalClasses.lean` supplies canonical compatible cocycles and
cohomological inputs in source form. Together with upper-basis/determinant
files this addresses the analogue of a quadratic presentation (paper §4.5,
especially Lemma 4.9/Corollary 4.10 and Proposition 4.13). It does not evaluate
the resulting Fitting ideal. Conversely, the compiled
`dyadic_idelic_annihilation` only takes a pre-existing `hθ` annihilation and
transports it through an injection. Neither implication can be reversed.

### Genuine special case

`RitterWeissStageScalarCaller.lean:154-176`,
`kernelWordDivisibility_of_split`, is a real proof for a layer having the
specified completely split depleted dyadic place. Pairing labels `(u,1)` and
`(-u,-1)` makes the whole word zero in the minus group ring, so every
determinant divides it. Its coefficient equality uses
`DyadicSaturation.coefficients_eq_of_split`, whose proof uses the Euler factor
at the split place and Fourier inversion. This does not cover a nonsplit
layer. I did not build its separate analytic closure: a direct dependency
scan found 19 unbuilt project modules for `DyadicSaturation`, including
`AbelianClassNumberMinus` and the analytic class-number files, so it is not a
microscope import of the required layers.

## 2. Generalized-Ribet alternative: still conditional on §3 arithmetic

`New/Congruences/BrumerStark/RibetNablaFitting.lean` proves an algebraic
implication, not an arithmetic existence theorem. For example,
`fitt_nabla_le_of_ordinary_congruence` still takes the Hilbert cocycle/local
snake compatibility, a suitable equivariant surjection, generating columns,
separation `hz`, annihilator test `hc`, precision/loss descriptions, and the
ordinary readings `hread`.

The more assembled path does not remove these:

* `LocalizedRibetDeterminant.lean:125-132`,
  `OrdinaryRibetTest.det_mem`, takes an `OrdinaryRibetTest`, a weight, and
  `G : StabilizedGlobalInput F p`,
  `ord : StabilizedOrdinaryInput F p G`, and
  `irr : StabilizedIrreducibilityInput F p G`.
* `LocalizedHilbertAttachment.lean:173-188` defines these. In particular a
  `StabilizedGlobalInput` is a function producing a `HilbertPointSystem` for
  every localized normalized point and every suitable bad set. The ordinary
  provision gives local filtrations at every auxiliary point and the
  irreducibility provision proves irreducibility of the distinguished
  specialization.
* The exact-name evidence in `SourceSearchEvidence.txt` lists every retained
  occurrence of `StabilizedGlobalInput`: its definition and consumers only.
  There is no term of this type, and no alternative construction of the two
  accompanying provisions, in the retained source/research Lean files.
* `CyclicLayerRibetIndex.lean:303-368` additionally packages the actual
  `ConeArithmetic`: the based Tate square and H5 bound, Euler readings, and
  `hecke`. Its `ideal_eq_of_tame_determinants` assumes the nonunit-fibre
  determinant memberships directly. Lines 509-519, `ideal_eq_of_cone_weights`,
  still require a weight-wise ordinary cuspidal congruence and
  `LocalizedAttachmentInput`.

Thus the phrase “ordinary congruence bounds the Fitting ideal” describes a
conditional transfer theorem. It is not evidence that the source already has
the congruence, its attached Galois representations, or the needed local
properties.

## 3. Exact paper dependencies, not an ex-nihilo missing axiom

The first unresolved Fitting inclusion corresponds to DKSW (14), and in the
summary (28). The retained paper's route is:

1. Theorems 2.15–2.16 (printed pp.18-20) apply the generalized Ribet lemma to
   a suitably constructed two-dimensional Galois representation and then use
   Theorem 2.3 to obtain the Fitting **inclusion**.
2. §3 constructs the required Hecke algebra/cusp family; Corollary 3.8 and
   Theorem 3.9 provide the congruence and annihilator test. §3.3 invokes the
   Hida–Wiles Galois representations and proves the local ordinary,
   irreducibility, ramification and characteristic-polynomial properties.
   These are exactly the kind of content left in `StabilizedGlobalInput`, its
   two provisions, and `ConeArithmetic.hecke`; they are not consequences of
   class formation or determinant formalism.
3. Theorem 2.7 upgrades inclusion to equality using Theorem 2.10 and the
   analytic class-number computation (Lemmas 2.11–2.13 and Theorem 2.14).
   Therefore even a completed length/`RibetIndexComparison` formalization is
   only half of Theorem 1.2.
4. Only after Theorem 1.2 does Theorem 2.4 (printed pp.8-9) pass through
   transpose/Selmer Fitting ideals, Lemma 4.21's exact sequence, and
   Proposition 4.7's quotient to get (8)/(9). Theorem 2.4 cannot be used
   backwards to prove its own Theorem 1.2 premise.

Consequently, citing the proved split-place calculation, presenting a basis,
checking Fitting base change, or character-nonvanishing as a replacement for
the missing inclusion would skip the main arithmetic content of DKSW. A valid
next proof must either construct the actual cusp/Galois-representation input
or give a new direct annihilation argument on the nonsplit layers. No such
construction was found in this source snapshot.
