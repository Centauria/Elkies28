# DKSW: first checked algebraic components

**Stage: three bounded source/application outcomes accepted in `smx4jco4v` and
rechecked by the coordinator. This is not DKSW Theorem 1.1 or 1.2, not a proof
of `DKSWDyadicUnits`, not ERH and not an Elkies28 solution. No public notes or
branch pushes are part of this checkpoint.**

Primary version: Dasgupta–Kakde–Silliman–Wang, arXiv:2310.16399v1, retained at
`.ultramath/smx4g9qm5/m4/sources/dksw-2310.16399v1.pdf`, SHA-256
`e32514db92247fb0a9b4e3fa120161df4ceaf88f5b1339144f26f996662cb6b0`.
The retained text is the matching `dksw.txt`.

The model change to `moonshotai/kimi-k3.1-pro` produced three distinct,
compiling results after the two unsuccessful DeepSeek attempts. That is not a
performance benchmark or a claim that DKSW is now close to complete; each
result has a sharply bounded scope.

## R1: Lemma 2.9 component reconstruction

[`DKSWLemma29Core.lean`](DKSWLemma29Core.lean) proves
`DKSW.SourceDAG.span_singleton_eq_of_components` and its one-sided membership
form. If the first map is surjective, the pair of restrictions is jointly
injective, both elements vanish in the other component and their images have
the same principal span, then they already have the same principal span.
The proof lifts the multiplier and applies joint injectivity to the difference.

Source correspondence: DKSW p.13, Lemma 2.9. This is only its ring-theoretic
core, not the full Fitting-ideal application. The integrated source version is
`New.Selmer.span_singleton_eq_of_components`, followed by
`fitt_eq_span_of_components`, in
`.scratch/literature/erh-totally-real/lean/Lib/General/Algebra/FittingIdealComponents.lean`.
The coordinator checked these declarations and their base-change application.

See [source DAG](SOURCE_DAG.md). In particular, the Euler identities and
Fourier inversion are already implemented, including
`ERH.LiteratureInputs.eq_of_character_sums`; a fresh abstract Fourier package
would be redundant.

## R2: exact C2 orbit and inverse-Frobenius readout

[`DKSWC2Orbit.lean`](DKSWC2Orbit.lean) sets `G = Multiplicative (ZMod 2)`,
`A = MonoidAlgebra ℚ G`, and uses a **regular** two-place divisor
`aP + b(cP)`. It is not a character-coordinate product action. Its typed
`orbitReading` evaluates

```
∑ g, χ(g) · coefficient at g⁻¹P
```

with the additive inverse `(-g)` in `ZMod 2` being the inverse-Frobenius label.
The theorem `p9_main_orbitReading`, assuming the same scaled (10) as the
rationalized P9 candidate, concludes that the reading of the module form of
(11) is `(a-b)(1-χc)`. Companions establish

- the explicit transformed divisor `(a-b)P+(b-a)cP`;
- reading `0` when `χc=1`;
- reading `2(a-b)` when `χc=-1`;
- every complex C2 character is even or odd, with an explicit sign character.

[The orbit report](OrbitResult.md) lists its exact definitions and limits.
This gives a real model of the inverse-orbit calculation, not a number field,
a unit, a genuine FinPlace valuation, an Artin L-value, or complete splitting.
It also leaves off-orbit valuations and literal `layerEulerReading` out.

## R3: necessary integral-interface correction

The first retained candidate [`DKSWP9MinusPart.lean`](DKSWP9MinusPart.lean)
has a valid rationalized `p9_main`, but its `A`-module `V` with `[Algebra ℚ A]`
does not faithfully model the paper's integral ideal/class groups.

[`DKSWP9Audit.lean`](DKSWP9Audit.lean) proves two explicit controls:

- under the rational-algebra hypothesis, every finite such `V` is a
  subsingleton, so it cannot contain a nontrivial finite class group;
- no such rational module exists on the additive group ℤ, so a free integral
  divisor lattice cannot be substituted either without rationalizing it.

The paper's (9) coefficient belongs to integral `Z[G]^-`, while the ideal
multiplication in (10) has the full-ring correction `(1+c)a`. Replacing the
acting ideal group by the minus quotient would incorrectly erase that
correction. The audit's `p9_main_integral` and `p9_main_integral_apply`
instead use

```
(1-c)*δ = ε,   δ•x = z + (1+c)•y
        ⇒       ε•x = (1-c)•z
```

in an actual module over an ordinary ring. This is the better integral
algebraic interface. It still does not construct the required source (9)
annihilation or the ray-class z,a witnesses; it exposes their exact need.

Read [the adversarial audit](IntegralInterfaceAudit.md). The comments in the
retained candidate have been updated to say this explicitly; its rational
proofs remain mathematically valid within their own declared domains, not as
automatic integral paper instantiations. The C2 development is explicitly a
rational formal-divisor control. No false claim of source fidelity is made.

## Still missing before calling `DKSWDyadicUnits`

The next genuine arithmetic work is not more abstract ring notation:

1. realize the source annihilation, giving (10) and its actual ray-class
   z,a witnesses, with the appropriate Z[G] to Z[G]^- quotient/lift treatment;
2. identify the integral divisor coefficients with the real FinPlace
   valuation of a constructed unit `u : Hˣ`;
3. show those become its inverse-orbit character sum and match
   `layerEulerReading`, including the proved dyadic trivial zero;
4. keep separate all off-orbit valuations, archimedean conjugation and
   T-congruence/unit-locality conditions.

`DyadicUnitCoefficients` and `DyadicUnitAdapter` are consumers of the external
statement, not proofs of it. This work does not locate a producer hidden in
the current Axiom code.

## Independent replay and trust boundary

Commands used serially in the current VM, with no concurrent large Lean job:

```sh
export LEAN_PATH="$PWD/.scratch/erh-interface-review:$LEAN_PATH"
lean -o .scratch/erh-interface-review/DKSWP9MinusPart.olean \
  research/elkies28-rank/checks/DKSW/DKSWP9MinusPart.lean
lean -o .scratch/erh-interface-review/DKSWLemma29Core.olean \
  research/elkies28-rank/checks/DKSW/DKSWLemma29Core.lean
lean -o .scratch/erh-interface-review/DKSWP9Audit.olean \
  research/elkies28-rank/checks/DKSW/DKSWP9Audit.lean
lean -o .scratch/erh-interface-review/DKSWC2Orbit.olean \
  research/elkies28-rank/checks/DKSW/DKSWC2Orbit.lean
```

`C2Orbit` carries its rationalized P9 prerequisites verbatim (with the same
documentation correction), so its one-file compile is standalone. P9Audit
imports the cached `DKSWP9MinusPart`. No upstream Lean 4.36 build, Mathlib
installation, `bnfinit`, class-group search or external publication was done.

Logs: `Build.log`, `Lemma29.replay.log`, `C2Orbit.replay.log`, and
`P9Audit.replay.log`. All principal `#print axioms` results are contained in
`{propext, Classical.choice, Quot.sound}`. The sources contain no `sorry`,
`admit`, new `axiom`, `opaque` or `native_decide`; the small controls use
ordinary kernel `decide`, not `native_decide`.

The recent p9 documentation correction changes comments only, not any proof
terms; the above commands replay the actual retained versions. A `Q`-algebra
module cannot be silently treated as an integral DKSW coefficient/action
interface just because its elaboration succeeds.
