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

## R4–R6: accepted second bundle (smx4k3onp)

The next split had three accepted results; its fourth direction,
nonarchimedean literal unit-locality, ended without an accepted solution.
The added sources below have all been replayed by the coordinator. Their
scope is a part of (9)–(11), not a complete DKSW unit construction.

### R4: quotient/lift algebra with the right two-stage structure

[`DKSWQuotientLift.lean`](DKSWQuotientLift.lean) uses a full commutative ring
`R` and a class module `M/P`, then takes its correction quotient by `(1+c)`.
`minus_annihilation_iff` gives a genuine lift `a` with `δ•x=(1+c)•a`.
`exists_principal_correction_of_minus_annihilation` next extracts class
membership:

```
∃z∈P, ∃a, δ•x = z + (1+c)•a.
```

`p9_integral_of_minus_annihilation` applies the already checked integral P9
step to that exact, un-rationalized equation. Multiplication by `1-c` gives
the (11)-shaped identity in the full module, lying in `P`.

The companion [`DKSWC2IntegralLift.lean`](DKSWC2IntegralLift.lean) makes an
integral, nontrivial control with the regular group ring acting on ℤ through
the trivial character. It proves nonzero correction, nonzero scalar and
quotient generator, actual quotient annihilation, and incompatibility of a
would-be minus-ring action with the full original action. An explicitly
abstract `P=⊥` test also runs the entire generic composition. Neither test
pretends to be a finite number-field class group or a unit existence proof.

See [the quotient/lift report](QuotientLiftResult.md) and fresh replay logs
`QuotientLift.replay.log`, `C2IntegralLift.replay.log`.

### R5: actual ray-class/smooth-principal kernel

[`RayClassObjectInterface.lean`](RayClassObjectInterface.lean) uses the
**unchanged** source `smoothUnits`, `divMap`, `divisorsOff`, `divD`, and
`principalDivisors`. Its `DivisorRayClass` is the literal
`divisorsOff H T ⧸ principalDivisors H T`, of the form abbreviated by
`DKRayClass`. It proves the canonical surjection, kernel, equality criterion
and smooth-unit generator criterion. The packaged witness provides

```
valuation_w(α - 1) < 1   and   (d_w = 0)    for every w∈T.
```

This supplies the `T`-principal correction with the correct nonzero field
element and congruence, not a global integral-unit assumption. Equality of
classes is exactly principality of their difference.

See [ray-class report](RayClassObjectResult.md). It distinguishes this
principal kernel from additive class-minus relations and the scalar
`minusGroupRing O[G]/(1+c)`. The source `LayerClassDuality` action additionally
requires `T`-stability; no undocumented DKLayerDual name is invented.
The group above remains a finitely supported integer divisor quotient, not
yet the source's full coprime-to-T fractional ideal equation.

For verification, the coordinator compiled the original narrow dependencies
directly from `.scratch/literature/erh-totally-real/lean/New/...`:
SelmerModule → ExtDual → RayClassDivisors → BurnsSequence, followed by the
new module. `RayClassObject.replay.log` records its standard-only axioms.

### R6: principal ideal to signed valuations and off-orbit zero

[`DKSWPrincipalDivisor.lean`](DKSWPrincipalDivisor.lean) applies to a Dedekind
domain `R`, fraction field `K`, a nonzero element `u`, and an honest assumed
relation

```
spanSingleton R⁰ u = d.prod (fun v n => (v.asIdeal : FractionalIdeal R⁰ K)^n).
```

It proves

```
-(v.valuation K u).log = d v,
v.valuation K u = exp (-(d v)).
```

The first proof actually compares a generator `a/b` using
`count_well_defined`, valuations at `a,b`, and
`FractionalIdeal.count_finsuppProd`, rather than equating abstract
coefficients without reasons. Off the support, the actual finite-place
multiplicative valuation is `1` (normalized additive order zero). Its
regular two-prime divisor recovers both chosen coefficients and all outside
orders.

[`DKSWPrincipalDivisorControls.lean`](DKSWPrincipalDivisorControls.lean)
constructs the true height-one primes `(2),(3)` and proves an honest factorization
of `(2 : Q)`: it gives normalized order one at `(2)` and actual valuation one
at `(3)`. These are positive/off-orbit numerical controls, not abstract
names introduced to hide an impossible DKSW hypothesis.

See [principal-divisor report](PrincipalDivisorResult.md) and
`PrincipalDivisor.replay.log`, `PrincipalDivisorControls.replay.log`.
The actual `FinPlace` abbreviation and source `ordAt` mapping have been
checked against this normalization.

### Precise remaining dependency after this bundle

The component chain is coherent only under its explicitly required source
relation:

```
(9) --quotient lift--> (10) --integral P9--> (11)
    --honest principal divisor--> coefficient valuation
    --off support--> valuation=1.
```

It is **not** a construction of DKSW's theorem. Before advertising a completed
dyadic-unit statement, one must still:

* instantiate this on the correct full-ring ideal/divisor group with its
  T-stable action and retain the required exact δ, not use the abstract C2
  control as a substitute;
* supply the genuine source annihilation and any missing class-level
  stickelberger/compatibility data;
* join rational C2's *formal* orbit readings to genuine integer orbit
  valuations and then `layerEulerReading`, including the correct dyadic
  depletion zero;
* finish archimedean compatibility and nonarchimedean unit-locality. The
  dedicated local-unit direction did not close these points.

This bundle does not assume away those steps, nor confuse the new
smooth-principal witness with an already constructed dyadic unit.

## R7–R9: ideal/divisor and local-unit interfaces (smx4mikcp)

This retry has all three bounded directions accepted after independent source
review and fresh compilation. They do not amount to DKSW Theorem 1.1/2.4 or
to a dyadic-unit producer. The initial DeepSeek retry yielded no accepted
artifact; the records only support these later Kimi outputs, not a benchmark.

### R7: genuine smooth-unit nonarchimedean congruence

[`SmoothUnitQuotient.lean`](SmoothUnitQuotient.lean) uses the source
`smoothUnits`, `primeAct`, `unitAct`, and `valuation_primeAct`. For
`σ : RingAut H`, `z ∈ smoothUnits H T`, and the explicit
`∀w∈T, primeAct σ⁻¹ w∈T`, it proves

```
z / unitAct σ z ∈ smoothUnits H T,
∀w∈T, w.valuation H ((z:H)/σ(z:H) - 1) < 1.
```

The essential identity is `v_{σw}(σx)=v_w(x)`. Once the transformed unit has
the same local congruence, the subgroup's division closure gives the desired
literal statement. Nonzero field elements, not global integral units, are
used. This neither assumes arbitrary automorphism stability nor proves that
`T` or `u` is stable at every other prime.

Remaining instantiation: prove the compatibility for a literal base prime `q`
of a dyadic layer, using its actual conjugation and set of primes above `q`.
See [local proof report](SmoothUnitQuotientResult.md).

### R8: multiplicative fractional ideals versus signed divisors

[`IdealDivisorBridge.lean`](IdealDivisorBridge.lean) supplies the nontrivial
facts missing between the earlier abstract quotient-lift and actual ideals:

- `idealDivisorEquiv` is the additive bijection between units of nonzero
  fractional ideals, under multiplication, and all finitely supported signed
  integer divisors, using finite factorization and prime-power reconstruction.
- `idealDivisorOffEquiv` restricts to `FractionalIdealsOff` and the unchanged
  `New.BrumerStark.divisorsOff`, with no valuation at `T`.
- `principalIdealOff` takes a smooth unit `z` to the genuine fractional ideal
  `(z)`, proving that it has zero count at `T`. Its divisor equals
  `New.BrumerStark.divD` through R6's `count_well_defined` valuation argument.
- `M := fractionalIdealsOff H T`, `P := principalIdealDivisors H T` is an
  explicit pullback of the unchanged principal divisor subgroup. Surjectivity
  onto R5's exact ray-class is proved, including equality by difference in `P`.

The combined correction theorem translates the old abstract R4 computation,
on an explicitly declared action whose `P` is assumed preserved, to

```
δ • x = (principalIdealOff z : M) + (1+c) • a
```

for some smooth field unit `z` and ideal `a`. This is an actual principal
fractional-ideal equation with the correct congruence predicate—it is not a
producer of `z`, of Theorem 2.4's annihilation, or of its `T`-stable action or δ.

See [ideal bridge report](IdealDivisorResult.md) and
`IdealDivisorBridge.replay.log`.

### R9: archimedean norms, ordAt and finite character readout

[`DKSWLocalUnitReadings.lean`](DKSWLocalUnitReadings.lean) closes two distinct
local gaps:

1. For `c : H ≃+* H` and `u = z / c z`, under the exact
   `∀φ, φ(c z) = star φz`, it proves `∀φ, ‖φu‖=1`. A unit coerces to a
   nonzero field element, and z is shown nonzero separately in the
   element-form lemma. This involves no CM instance or involutivity premise.
2. The source `ordAt H w` is identified with `-(w.valuation H u).log` through
   the actual `valuationOfNeZero_eq` and exp/log identities. With R6's true
   principal factorization of `(u)`, this gives `ordAt H w u = d w`, and hence
   `∑ g, χ g * (-log(v_g(u))) = ∑ g, χ g * d(v g)`.

These use compatible archimedean inputs and an honest principal factorization,
not merely pointer renaming. They do **not** construct the required unit,
annihilation or L-function value. Remaining theta reading can now be stated
pointwise or as the finite sum
`∑ g, χ g*d(v g) = ∑ g,χ g*θ(layerPlusEmb …)`. Once supplied, the already
existing `dyadic_theta_all_complex_readings` evaluates it to
`layerEulerReading`; that next step is outside R9.

See [readings report](LocalUnitReadingsResult.md). The dyadic trivial-character
depletion zero is already proved elsewhere (a dyadic place contributes `1−1`),
not inferred from p9. The `n=1`, `F=Q` base case still cites classical
Stickelberger in the paper and has not been developed here.

### Residual core after R7–R9

Now the precise remaining mathematics is not generic divisor rounding:

- Theorem 2.4/source (9), generalized Ritter–Weiss, modular forms,
  Ribet and Fitting proofs in the rest of the 56-page paper;
- instantiation of its true integral lift and stable action on the exact
  fractional ideal/ray group, with all T and plus/minus conditions;
- the actual divisor/Theta-to-layerEulerReading reading, including the
  remaining finite Fourier summand and base `$n=1$` classical theorem.

All three new modules were built with only standard axioms, with direct source
dependencies rebuilt where appropriate:
`SmoothUnitQuotient.replay.log`, `IdealDivisorBridge.replay.log`, and
`LocalUnitReadings.replay.log`. No full Axiom 4.36 compile, `bnfinit`,
publication or root-rank result follows.

## R10–R12: stability and the remaining integral/p-adic split

All three directions in `smx4oslg0` have been checked, compiled by the
coordinator, and accepted narrowly. Their overall run's `solved` label is for
those directions only. DKSW's actual Fitting–annihilation and Euler reading
stay open.

### R10: base-prime stability for F-algebra automorphisms

[`BasePrimeStability.lean`](BasePrimeStability.lean) uses `Ideal.comap_comap`
and the fixed-base pointwise equality to prove

```
(primeAct σ.toRingEquiv⁻¹ w).under (𝓞 F) = w.under (𝓞 F).
```

Here `σ : L ≃ₐ[F] L`; the source locator is New's `FinPlace.below F` with the
upstairs algebra map. It also has the source-shaped `.comap` proof and the
`intEquiv` primeAct argument, so it does not require a blanket RingAut
stability result. For `q : HeightOneSpectrum (𝓞 F)`, the inverse action
preserves `{w | w.under (𝓞 F)=q}`. The result propagates to the already
compiled smooth-unit quotient.

The tower theorem supplies the exact shape
`(w.under E).under F = w.under F`, and hence
`primeAct σ⁻¹` also preserves the set
`{w | w.under E .under F = q}` used by `layerPlacesAbove`.

See [base-prime report](BasePrimeStabilityResult.md) and
`BasePrimeStability.replay.log`; its ten main declarations have standard
axioms only. **Not yet instantiated:** the literal dyadic scalar tower and
`layerConjugation` at base `q`. The report distinguishes the general
F-algebra statement from the remaining adapter that must compile with
`layerBaseAlgebra` and the intended concrete tower, rather than simply naming
that tower in a comment.

### R11: explicit fractional-ideal/ℤ[G] action and stability of P

[`FractionalIdealAction.lean`](FractionalIdealAction.lean) transports the
public `New.BrumerStark.divAct` along the checked
`idealDivisorOffEquiv`. It is therefore an actual action on nonzero
fractional ideals away from `T`, not a convenient fake quotient action on
some synonym for the ray class group.

It proves that the transported action preserves `principalIdealDivisors H T`.
This uses the genuinely equivariant source lemma
`divMap_smoothAct` and `divAct_mem_principalDivisors`: `(g d)_{g w}=d_w`, with
the `StablePrimes` hypothesis retained. The generator match is exactly the
canonical principal off-corrections, not just any integers in a quotient.

For commutative `G`, actual `Representation` and `Module.compHom` form an
integral `ℤ[G]` module. Finite-support induction extends generator stability
to all its scalars, and `principalSubmoduleOfGroupAction` supplies **the same**
P that the previously generic `principalSubmoduleOfStable` asked for.

See [action report](FractionalIdealActionResult.md) and
`FractionalIdealAction.replay.log`. A concrete `StablePrimes` instance still
needs the desired layer/base input; this result does not invent it, nor does
it prove annihilation, δ or Euler reading.

### R12: a real obstruction to reflecting tensor-zero to integral nonzero

The closest generic New declarations located at the time of this audit are
`New.OddPart.RitterWeiss.Tate.minus_tmul_eq_zero_of_mem_fitt` and the dyadic
idelic annihilation theorem. They give zero after tensoring, in the quotient
form indicated by their source types. They do not automatically exhibit a
scaled integral δ nor the literal ideal-level `h9`.

[`DyadicTensorLoss.lean`](DyadicTensorLoss.lean) provides a finite quotient
control. It proves `3` is a unit in `ℤ_[2]`, while
`2 • (1 : ZMod 3) ≠ 0` and its representative modulo the zero submodule is
still nonzero. Nevertheless both pure `1`-tensors are zero. The reason is
unit availability in `ℤ_[2]`, not false representatives.

This is **not** a refutation of DKSW Theorem 1.2/2.4. Rather, it shows that
those displayed tensor-zero conclusions alone cannot supply the required
integral class annihilation. The remaining path needs actual scaled/integral
lift objects, the correct ideal/module identification and the away-from-2
argument provided by the paper; formal tensor relations cannot replace them.

See [tensor boundary report](DyadicTensorResult.md) and its fresh replay.
The separate full-chain compatibility failure described there provides no
new theorem and is not used here. Likewise the `n=1, F=Q` classical
Stickelberger case remains residual.

### Exact focus after this checkpoint

The broadly useful front-end interfaces are now materially more precise:
base-prime stability, P stability and standard finite valuation/archimedean
readout exist in compiled form. The next key issues are specifically:

- assembling those instances for the real layer (including scalar-tower and
  conjugation/base-q consistency), with a real scaled integral lift δ;
- proving the actual annihilation on the corresponding fractional-ideal class
  group with the full correction, then principal-unit/divisor construction;
- matching the resulting true integer coefficients to Theta/
  `layerEulerReading` and resolving `n=1` externally or by a proof.

Ritter–Weiss/generalized Ribet/Fitting/modular-form core work remains largely
ahead. None of these interfaces substitutes for that core theory or gives an
Elkies28/rank/Dedekind-ERH conclusion.

## R13: exact coefficient kernels, without hiding the lost scalars

`smx4q9ome/m1` was accepted in the sharply bounded scope of
[the integral-kernel result](IntegralKernelResult.md), after an independent
source and proof review. Four new modules were freshly rebuilt serially; the
coordinator log is `IntegralKernel.replay.log`. All 15 principal declarations
have only the three standard axioms.

* `DyadicIntegralKernel.lean` proves for every additive commutative group `Q`
  that `1 ⊗ q = 0` over `ℤ₂` **iff** some integer `m` not divisible by two
  satisfies `m • q = 0`. Finiteness of `Q` is not needed. The forward proof uses
  flatness and the equational criterion for tensors; congruence modulo two
  selects an odd coefficient. The converse uses that `m` is a unit in `ℤ₂`.
* `AwayTwoIntegralKernel.lean` proves that tensor vanishing over
  `Localization.Away (2 : ℤ)` yields `(2^N : ℤ) • q = 0`. Clearing finitely many
  denominators and the Bézout identity recover `q = 0` from both relations.
* `DyadicMinusIntegral.lean` applies the previous accepted exact quotient/lift
  relation, preserving the full coefficient ring, actual `MinusClass`, and the
  separate unquotiented `(1+c)` correction. From both displayed scalar-extension
  inputs it gives literal integral `(9)` and an equation
  `δ • x = z + (1+c) • a`, `z ∈ P`. Dyadic vanishing alone still leaves the odd
  factor, as the earlier `ZMod 3` control predicts.
* `DyadicRayClassIntegral.lean` applies the same theorem to the unchanged
  divisor ray class. It returns the actual smooth-unit principal-divisor
  witness, its `T`-congruences, and its support condition, with the same two
  precise tensor inputs.

This corrects any simplification of R12 into a tensor no-go: the honest
quantitative statement is odd-scalar loss, not necessarily total loss.
Conversely, it does **not** make the existing idelic vanishing an unscaled
integral equation. Those scalar extensions still have to be connected to the
same actual class element. The report explicitly retains the actual
`S₂`-localization/ray-class transport, normalized `Θ/2^(n−1)`, source Fitting,
away-from-two and `n=1` inputs as open.

## R14: general action compatibility, literal layer still uncompiled

`smx4q9ome/m2` ended without a solution. `ActionIdentity.lean` alone was
replayed by the coordinator: four general declarations compare `primeAct` with
a Galois finite-place action satisfying an explicitly assumed ideal
compatibility, and construct the corresponding `StablePrimes`. Its three
unused-instance warnings are harmless; all four axiom reports are standard.
See `ActionIdentity.replay.log`.

The literal `layerPlacesAbove`/`layerConjugation` adapter in
**Historical status at `smx4q9ome`:** its
`.ultramath/smx4q9ome/m2/DyadicLayerInstantiation.lean` did not compile, and
the matching 4.36 layer dependencies had not yet been built. A small dependency
attempt failed in `ContinuousCompletionMap.lean:88` over the 4.33/4.36
`ramificationIdx` API. This was an elaboration/toolchain boundary, not a
mathematical counterexample. It is superseded by the completed R15 toolchain
and adapter build below; its original failure evidence remains in
[the layer audit](LayerInstantiationBoundary.md) and
`LayerDependencyAudit.txt`.

A further coordinator source check found `RitterWeissRayAction.rayNorm_eq_range`:
under its specific action compatibility, it identifies `rayNorm` with the
range of `id + c`. This does not trivialize the residual work: the actual group
and action still need to be transported to the ideal class module, together
with `S₂` descent and the normalized scalar input. It does localize the next
module-transport question and avoids reinventing the norm-range identity.

The R10–R14 checkpoint therefore adds real coefficient-level information and a
small checked compatibility API, **not** literal DKSW annihilation, a constructed
unit or an Elkies28 upper bound. R15 now supplies the separately missing
literal layer instantiation.

## R15: real 4.36 layer instantiation and stable local congruence

[The Lean 4.36 result](Lean36/README.md) resolves the toolchain boundary and
compiles the true dyadic layer adapter. The exact locked source `c578e9b1` is
used with Lean `611c117b` (4.36.0), Mathlib `fc4f59e5`, and the pinned
DedekindZetaZeroFree revision. An explicit process-level check records the
actual compiler path and version; no 4.33 executable or library leaks into
this build. No global toolchain upgrade was made.

The selected two-target layer build completed 30,200 Lake jobs successfully
in 2 h 55 m. Its checked internal import traversal is 467 modules (`Lib` 408,
`New` 59); all are built. `BaseModules.tail.log` retains the completion
receipt, and `Lean36/replay.sh` reproduces the three adapter modules against
these caches. Earlier runtime observations about a much smaller dependency
closure were corrected rather than concealed by the changing Lake counter.

Five genuine layer-specific results are now checked:
`primeAct_inv_mem_layerPlacesAbove`,
`layerConjugation_primeAct_inv_mem_layerPlacesAbove`,
`layerConjugation_div_unitAct_mem_smoothUnits`,
`layerConjugation_valuation_div_aut_sub_one_lt_one`, and
`stablePrimes_layerPlacesAbove`. They use the actual layer and conjugation,
and explicitly `New.BrumerStark.smoothUnits`. Together with three smooth-unit
and four action-identity declarations, all **12** principal axiom reports are
standard only. Two nonfatal proposition/def reducibility linter warnings and
three unused-number-field warnings have no proof-theoretic effect.

The repair uses the pinned subtype tower, a noncolliding local name for the
group notation, coherent section binders, and precise `smoothUnits`
qualification. It does not substitute generic fields or alter the targeted
mathematical conditions. This is exactly the literal layer stability/hT and
its congruence; it is **not** normalized `Theta`/Fitting or idelic
(9)/(10)–(11) evidence, S2-to-ideal-class/rayNorm transport, Away(2), a
constructed unit, `layerEulerReading`, or n=1. The broader open arithmetic
objective still stands.

The subagent deadline was not falsely presented as a resumable VM interruption;
`ultramath_resume` accepted neither an active run nor the expired deadline.
The coordinator finished this bounded repair from the saved files/caches. No
independent post-repair model review is claimed. The Lean kernel builds and
coordinator's statement audit are the evidence here.

## R16: precise missing Fitting/Hecke inputs (smx4zbdnr/m1)

The accepted J contribution is a
[source and alternative-input audit](FittingCoreAudit.md), not a new
annihilation or unit theorem. The determinant-first unresolved proposition is
`KernelWordDivisibility`: a determinant presentation and its Fitting generator
do not by themselves prove that every smoothed integral word is divisible by
this determinant. The actual theorem `kernelWordDivisibility_iff_unmarked`
expresses exactly the missing unmarked Ribet/Fitting inclusion; its source
comment expressly says that this is not proved there.

The alternative Generalized-Ribet transfer route still requires genuine
`StabilizedGlobalInput`, ordinary filtrations, irreducibility and attached
Hecke/Euler inputs. The inspected definitions and Hecke consumers do not
construct the global interpolation data from class formations or determinant
formalism. The bounded literal-name/source search finds only definitions and
consumers of that package at this checkpoint. This is a precise source-snapshot
boundary, not a universal nonexistence claim or a prohibition on alternative
cohomological proofs. A stale comment claiming a nonexistent
`kernelWordDivisibility_of_character_word_count` is explicitly not used as a
producer.

Primary-paper comparison confirms the distinction: DKSW Theorem 2.7 transforms
an existing inclusion into equality using its analytic/length input. It cannot
replace the separate generalized-Ribet construction behind that inclusion
via Theorems 2.15–2.16 and §3. Likewise supported-character nonvanishing is
not determinant divisibility. The genuinely proved split-place exception is
retained as a special case, not generalized to a nonsplit layer.

The final `CoreAudit.lean` does **not** add a theorem. It prints axioms for five
already present transport declarations. `FittingCoreAudit.replay.log` records
the coordinator's successful independent rebuild from the exactly matching
bytes with the actual Lean 4.36 executable. All five existing declarations
have only the standard axioms. This evidence prevents a conditional transport
from being mistaken for the missing arithmetic producer; it does not close
Fitting input, unit construction, `DKSWDyadicUnits`, or the original rank goal.

## R17: actual layer principal correction and $(1-c)$ generator

`smx4zbdnr/m8` completed the real E component in
[`LayerPrincipalCorrection.lean`](LayerPrincipalCorrection.lean), with the
[scoped report](LayerPrincipalCorrectionResult.md) and independently rebuilt
[`LayerPrincipalCorrection.replay.log`](LayerPrincipalCorrection.replay.log).
All ten reused helper sources are byte-identical to the accepted project files.

Six declarations now prove, on the actual layer, not a stand-in module:

* full `MonoidAlgebra ℤ GAL` stability of the genuine ray-principal fractional
  ideals, from the checked literal `stablePrimes_layerPlacesAbove`;
* the exact equivariance `g • (z) = (smoothAct g z)` in the canonical
  ideal/signed-divisor module;
* principal-ideal of a unit ratio is subtraction in the additive ideal group,
  and therefore `(1-of c) • (z) = (z / smoothAct c z)`;
* with the genuine two-stage minus h9 retained as the sole annihilation
  premise, actual smooth $z$ and coprime $a$ satisfying (10); and with
  $(1-c)\delta=\varepsilon$, the explicit (11) principal ideal
  $\varepsilon \cdot P=(z/\mathrm{smoothAct}\ c\ z)$, using `layerConj_sq`.

This closes the real principal stability and generator portion of DKSW
(10)–(11). It supplies neither normalized $\delta,\varepsilon$ nor h9, the
idelic/S2 transport, away-from-2, unit endpoint or local character conclusions.
Ten helper modules and the new module were rebuilt in a fresh source root in
about 95 seconds; all six new principal axiom lists contain only the standard
three.

## R18: actual orbit coefficients and forward character readings

`smx4zbdnr/m9` complements that construction in
[`ThetaDivisorReading.lean`](ThetaDivisorReading.lean). It proves the explicit
integral word equals source `inverseClassTheta` and evaluates the genuine
divisor action on `single P 1`. Under the actual free-orbit hypothesis, its
coefficient at $s\bullet P$ is the inverse signed label of $s$. An honest
`divMap` relation then gives both that valuation and its full complex character
sum, not a naming-only interpretation. A `c`-even coefficient law gives zero
sum by reindexing into paired halves, including the unit-side trivial-character
valuation sum.

That is checked forward arithmetic for the endpoint's inverse-orbit reading,
not an analytic identity. `layerEulerReading`, quotient reindexing and
(11)-normalization still require the explicitly identified analytic imports;
the failed probe is not retained as a theorem. The coordinator rebuilt the
module under actual Lean 4.36 (`THETA_DIVISOR_OK`), and all ten principal
axiom reports are standard. No L-value, normalized δ or h9 is assumed.
The two results are meaningful actual field/divisor/unit progress, but not a
finished DKSW unit or the Elkies equality.

## R19: semantic controls, actual local units, and final-power assembly

The accepted K/F/I/H components are now collected in
[`UnitConstruction/`](UnitConstruction/README.md) and
[`ClassicalJacobi/`](ClassicalJacobi/SOLUTION.md).
They use the genuine layer and retain their arithmetic premises.

* **Non-vacuity:** eleven new semantic declarations show that the
  specialized `HasUnitSubStar` premise implies at least two infinite places,
  so rank-one $E^+$ cannot occur. They also construct nontrivial conjugation
  and odd characters, a nontrivial free orbit, large smoothing primes, and
  inhabited full-splitting Frobenius hypotheses using actual Chebotarev.
  This excludes only the $n=1$ branch of the **specialized endpoint**; it is
  neither vacuity nor a solution of the general classical case. The semantic
  rebuild audits three unchanged upstream declarations as well.
* **Local unit construction:** sixteen checked declarations take a true
  ideal equation (10) to $u=z/\operatorname{smoothAct}(c)z$, with the actual
  principal ideal $(u)$, pointwise normalized valuations, norm one under all
  complex embeddings, original smoothing congruences, and support above the
  selected base prime. The source group-ring induction handles integer
  scalars and its places; no generic support axiom is added.
* **Power and assembly:** `RefinedUnitPower.lean` has seven standard-axiom
  reports and `EndpointFromPrincipalCorrection.lean` three. From a genuine
  (10), an honest orbit-divisor equality, and the scaled raw character sum,
  the latter constructs the actual unit and takes the $2^{n-2}$ power to
  obtain unscaled inverse-orbit readings. The full explicit $q$ premise is
  present in `EndpointInspect.log`; an earlier draft missing that binder was
  not accepted.
* **Classical components:** the Jacobi replay rebuilt one unchanged library
  module and four new modules, with sixteen standard-axiom reports. It
  proves actual cyclotomic/layer/rational-cyclotomic membership, local orbit
  orders, valuations, decomposition and archimedean facts. The analytic
  `floorDiff` dictionary and final classical congruence still remain.

These are compiled bounded components. None supplies normalized $\delta$,
source annihilation, or a proof of `DKSWDyadicUnits`.

## R20: analytic dictionary and complete-split stabilizer receipts

The targeted Lake build for
`New.LiteratureInputs.DyadicSplitStabilizer`,
`New.LiteratureInputs.BrumerStarkTheta`, and
`New.LiteratureInputs.DyadicUnitAdapter` now exits 0 (30,897 jobs including
already cached/replayed dependencies). Its object hashes and the short
terminal receipt are retained in [`AnalyticDictionary/`](AnalyticDictionary/README.md).
The corrected audit imports all three targets and succeeds with eleven
standard-axiom reports for the two dyadic theta-readout theorems, odd-value
nonvanishing, quotient bijection and label identity, stabilizer and below-place
lemmas, original-orbit coefficient extraction, and two theta comparison
results. In particular `ERHLiteratureInputs.layerQuotient_eq_one_of_smul_eq_of_isFrob_layerKer`
is now genuinely compiled, not merely read as source.

The old audit had failed only because this target import was missing. The
computation and proof statuses are separate: these are dictionary controls,
not a producer of the unit consumed by `DyadicUnitAdapter`.

## R21: full, unlocalized ray transport (smx4zbdnr/m5)

[`RayTransport/`](RayTransport/README.md) contains six modules accepted as
bounded component 9. The coordinator independently rebuilt them and both
integral-kernel prerequisites from matching bytes: eight successful builds
and 29 standard-axiom reports, ending in
`M5_INDEPENDENT_REPLAY_OK`.

The chain uses the actual one-real-place injection to reach full $S=\emptyset$
idelic ray classes, expands the genuine source $\mathbb Z[G]$-action into
signed full-ray twists, and transports the same finite sum to divisor ray
classes over $\mathbb Z_2$ and `Localization.Away 2`. Quotient-kernel
extraction returns a genuine smooth unit $z$ and correction representatives
$a,ca$ with $[ca]=c[a]$. Dyadic input alone gives the necessary odd scalar;
a same-class two-power or `Away(2)` relation gives the unscaled equation.
A separate module proves that localized zero retains an $S$-supported
correction, explicitly blocking the false $S_2\to$full implication.

This removes a genuine transport gap. It still requires the actual
one-real-place normalized annihilation and the genuine full-dual
away-from-two arithmetic; it does not prove either.

## R22: raw direct annihilation and split/saturated layers (smx4zbdnr/m7)

[`DirectAnnihilation/`](DirectAnnihilation/README.md) contains accepted
bounded component 10. Three modules were independently rebuilt with 24
standard-axiom reports (`M7_INDEPENDENT_REPLAY_OK`). Signed coefficient
symmetry explicitly factors the literal `inverseClassTheta` as $(1+c)A$ in
the integral group ring. An explicit integral one-real-place map uses a
fixed-place injectivity theorem, so cone annihilation descends to the full
ray-minus quotient **before** scalar extension. The actual analytic split
theorem supplies the sign symmetry in split layers and in saturated physical
layers $2^b\mid P.q_1(s)$, with identical-representative tensor corollaries.

The raw zero obtained this way is not DKSW's normalized
$\Theta/2^{n-1}$ relation and must not be used to cancel a power of two on a
module. The general nonsplit Ribet/Fitting inclusion remains unproved, as
are normalized ideal (9), literal unit production, and Elkies28.

## Current first missing inputs after R19–R22

1. For the general endpoint, the normalized global Stickelberger/Fitting
   input on the correct one-real-place class module, including the nonsplit
   general case. The raw split/saturated result does not replace it.
2. A genuine full-dual away-from-two relation for the **same normalized
   class**. The odd-guarded `StrongBrumerStarkStatement 2` remains unusable.
   Direction D has a separately developing conditional full-dual transport;
   it is not counted as accepted arithmetic here.
3. Join a true normalized full (9)/(10) to the selected orbit divisor,
   match its scaled coefficients against the now-built analytic dictionary,
   and transport the finite group unit to the literal quotient
   `RibetLayerQuotient` with the original quantifier order and all four
   conclusions. These are real assembly goals, not already discharged
   hypotheses.
4. For the paper's general $F=\mathbb Q$, $n=1$ theorem, connect the Jacobi
   components to the analytic reading and final smoothing congruence.
   The specialized endpoint's exclusion of this branch says nothing about
   that separate source theorem.

Ten directions of `smx4zbdnr` are accepted at this checkpoint. That count
means ten scoped checked components, not a completed DKSW theorem, ERH, or
rank proof. Directions B and D continue independently.

## R23: genuine full-dual to original-class away-from-two transport

Accepted direction D (`smx4zbdnr/m3`) is now
[`AwayTwo/`](AwayTwo/VERIFICATION.md), bounded component 11. Four specialized
new modules establish the ordinary Pontryagin dual transfer, its genuine
contragredient form, and specialization to the full unlocalized divisor ray
class group. Together with the two unchanged integral kernels, the independent
replay has six successful builds and 26 standard-axiom reports.

The dual argument uses character separation, removes $(1+c)$ by
antisymmetrization, and introduces exactly one factor $2$ via
$[c(an)]=-[an]$. The group-ring involution has the checked relationship
$(\theta^\#)f=f\circ\theta$. On the actual layer, basis scalars expand as the
same signed divisor twists used by R21, and the `normImage` correction equals
the principal-divisor star range. Given the genuine full-dual Strong
Brumer--Stark Fitting membership, the result is the literal `Away(2)` tensor
zero or two-power annihilation on the original class, not merely a character-
or group-ring-localized statement.

This does not prove that remaining membership. In particular the retained
`DK13LayerStatement` is only a proposition with `[Fact (ℓ ≠ 2)]`; it cannot be
silently instantiated to discharge the dyadic requirement.

## R24: literal normalized analytic/quotient assembly completed conditionally

Coordinator-written
[`QuotientCharacterSum.lean`](UnitConstruction/QuotientCharacterSum.lean) and
[`EndpointNormalizedAssembly.lean`](UnitConstruction/EndpointNormalizedAssembly.lean)
now compile against the real dictionaries and accepted local-unit work.
`exists_unit_of_h10_normalized_coefficients` consumes an actual normalized
ideal/divisor equation, its integral relation $N\vartheta=\theta$ for
$N=2^{n-2}$, and the genuine Dirichlet/smoothing data. It produces a unit
with the exact four conclusions on the profinite quotient: off-prime valuation
one, archimedean norm one, the inverse-orbit `layerEulerReading`, and the $T$
congruence. The final sum and characters use `layerQuotientEquiv.symm` and
the proved label identity; the same $N$ normalizes coefficients and powers
the unit. The three new principal axiom reports are standard.

The quotient/analytic assembly gap described at R19 is therefore closed
**conditional on those actual normalized ideal inputs**. This is not a proof
of `DKSWDyadicUnits`: the normalized global annihilation and underlying
full-dual membership remain. The fixed-prime arithmetic inputs must still be
constructed for every required sequence of primes. Eleven bounded swarm
components are accepted; normalization direction B is still active and is
not counted as a new result merely because its drafts are becoming sharper.

## R25: conditional one-fibre normalization complete; bounded run ends

Accepted direction B (`smx4zbdnr/m6`) is retained in
[`Normalization/`](Normalization/NORMALIZATION.md). Two new modules, plus a
fresh rebuild of the genuine `RitterWeissArchJoinLayer` source, independently
pass with 12 standard-axiom reports (`M6_INDEPENDENT_REPLAY_OK`).

The first module extracts a genuine $\delta\in I$ with $\delta2^k=\theta$
from $\theta\in I(2)^k$, without coefficient division or cancellation. On the
actual dyadic minus ring it proves $(1-c)\delta=2\delta$ and the necessary
$n\ge2$ arithmetic for equations (10)–(11). The second proves
`fitt(all) = fitt(one-fibre) * 2^(n-1)` on real `markedArchSquare`/`Nabla`
cones and returns a normalized factor and normalized annihilator. The exponent
arises from disjoint complementary fibres and their covering list, not from a
truncated subtraction guess or an ideal cancellation claim.

This closes the conditional archimedean normalization question identified at
R19–R24, with the exponent and one-fibre module genuinely matched. It still
consumes the raw fully marked membership `hθ`; it does not produce that
membership. Read together with R21–R24, the remaining inputs are now
precisely the normalized global class equations (whose nonsplit general
Ribet proof is missing) and the genuine full-dual Strong Brumer–Stark
membership. Both remain outside the checked sources rather than being hidden
in another hypothesis.

All 12 directions of `smx4zbdnr` have now been accepted and the run has ended
as solved **in those bounded components**. This is not a solution of the
third paper's theorem, ERH, or the original rank target. Some bounded pieces
are conditional on these deep inputs and others cover only split/saturated
layers. No further restart is warranted merely to reproduce them.

## R26: Generalized-Ribet progress from actual localized cuspidality

`smx5gtn16/m7` produced the first accepted component of the renewed attack:
[`CuspidalIrreducibility.lean`](GeneralRibet/CuspidalIrreducibility.lean) and
[`GeneralSelmerRibet.lean`](GeneralRibet/GeneralSelmerRibet.lean).
The coordinator independently rebuilt both (`jmx5h8701`), obtaining eight
standard-axiom reports (`SMX5GTN16_M7_REPLAY_OK`). A separate m4 source found
the same irreducibility observation; it is not counted as another independent
arithmetic advance.

The localized cusp form's nonvanishing and the auxiliary ordinary filtrations
supply target irreducibility through the already existing ordinary cusp
representation theorem. Consequently every `StabilizedGlobalInput` yields its
`StabilizedIrreducibilityInput` without a separate irreducibility provision.
This propagates through localized attachment, ordinary/cofinal determinants,
and `IntegralRibetIndex`. The last theorem composes the determinant-ideal
equality with the actual Selmer presentation and its dual rows, giving the
literal `D.polynomial ∈ Fitt(D.selmer) ⊔ (X^D.order-1)` for arbitrary `p`,
including `2`.

The genuine remaining inputs now stand out: the global compact `G`, auxiliary
ordinary flags, cusp congruence, and `ConeArithmetic` square/H5/Euler/Hecke
data. The target membership is not a hidden field in `ConeArithmetic`; the
last equality uses the determinant presentation. It is still not
`KernelWordDivisibility`: `D.selmer` comes from `Sel.minusAct`, not the fully
marked Ritter–Weiss cone. No fully marked hθ, full-dual Strong BS,
normalized ideal unit or general classical theorem is claimed here. This is
a real new arithmetic producer, but a bounded one.

## R27: target-free auxiliary Hida interpolation unlocks the Ribet consumers

`smx5gtn16/m1` identified a second, substantially simpler route through the
retained Hecke library. Its sources and independent replay are in
[`AuxiliaryRibet/`](AuxiliaryRibet/RESULT.md). The original
`AuxiliaryHilbertAttachment` was independently rebuilt as well as both new
modules; all six reports (five new declarations and the cached producer)
contain only the standard three axioms (`SMX5GTN16_M1_REPLAY_OK`).

The critical distinction is that `AuxiliaryHilbertPoint.rho` has only domain
`Aux`. It does not contain a target `rho none`. The existing producer
`StabilizedAuxiliaryInput.attachment` interpolates target Frobenius data from
these auxiliary Hida representations and proves target ordinary/irreducible
properties using localized cusp data. Thus no `StabilizedGlobalInput`, its
ordinary flags, or an extra irreducibility provision is required on this
route. R26 remains a valid cusp proof, but this alternative uses the older
cached producer and does not count as another copy of that core.

`OrdinaryRibetTest`, `CofinalRibetTest`, and `IntegralRibetIndex` therefore
now need only the auxiliary package. On the actual cyclic cone,
`ideal_eq_of_cone_auxiliary` and `ideal_eq_of_cone_cusps_auxiliary` retain
literally `span(matrix.det)=span(theta)`. The latter takes precisely
`A : ConeArithmetic`, `D.tameCusps`, and the target-free auxiliary package;
the cofinal congruence supplies its weights through
`integralIndexOfCone_cusp`.

The real remaining arithmetic is not hidden: construction of the
Hida–Wiles `AuxiliaryHilbertPoint`, the cofinal cusp congruences, and the
actual `ConeArithmetic` bases/H5/Euler/Hecke data. `D.selmer` still is not
equated with the fully marked cone and no normalized unit or full-dual
membership is manufactured. The paper's remaining fully marked/full-dual and
classical obligations are therefore addressed by the continuing members, not
declared solved by this route simplification.

## R28: complete split and saturated literal DKSW unit theorems

`smx5gtn16/m3` has now supplied a complete **restricted endpoint theorem**,
not merely an interface. Its
[`SplitSaturated/`](SplitSaturated/RESULT.md) sources prove
`DKSW.SplitSaturated.dkswDyadicUnits_of_split` and
`dkswDyadicUnits_of_saturated` for the untouched
`ERHLiteratureInputs.DKSWDyadicUnits` proposition. The coordinator's
independent replay has seven standard-axiom reports
(`SMX5GTN16_M3_REPLAY_OK`).

The argument is stronger than the raw split factorization of R22. At a fully
split depleted dyadic place, the genuine analytic constancy theorem makes
the coefficients constant on the whole finite quotient. Their zero
trivial-character sum forces that constant to zero. Positive and negative
`layerClass` sheets are covered by the quotient; labels without a lift vanish
by the existing theorem. Therefore **every coefficient is zero**, including
off-orbit labels. The actual Dirichlet/integrality producers then give zero
on every `layerEulerReading`, and `u=1` proves all four clauses directly.

The split hypothesis has real arithmetic meaning and is not the desired unit,
h9/hfit or full-dual input. In the saturated theorem,
`2^b ∣ P.q₁ s` simply produces that depleted place via the accepted R22
arithmetic. Full endpoint quantifiers, the initial `HasUnitSubStar` arrow,
odd smoothing/non-split primes, arbitrary completely split prime `P′`, all
complex characters and the direct smoothing congruence remain intact.

Outside this condition, the argument stops exactly at the loss of coefficient
constancy. It does not prove nonsplit Ribet/Fitting membership, general DKSW,
a full-dual member, or the general classical Jacobi theorem. Nevertheless,
this is an independently checked complete special case of the literal unit
statement, a genuinely new result beyond raw special-case annihilation.

## R29: genuine §3.3 GL2 filtration matrix, including repeated roots

`smx5gtn16/m4` adds a precise local Lemma 3.12 component in
[`Lemma312/`](Lemma312/RESULT.md). The theorem
`ERH.DKRibet.exists_gl2_conj_of_minpoly_eq_quadratic` constructs an actual
`M : GL (Fin 2) K` with
`M⁻¹ A M = ![u,0;-1,c-u]`, from the quadratic minimal polynomial and the
corresponding root relation. The independent rebuild has one standard-axiom
report. Its older `StabilizedIrreducibility.lean` shares the core of R26 and is
explicitly not counted as new work.

The proof uses a quadratic minimal polynomial to exclude scalar endomorphisms,
constructs $v,f(v)$ as a cyclic basis, obtains the companion matrix, and uses
`Basis.is_basis_iff_det` plus `RingHom.map_det` to get a genuine matrix unit
over any commutative $E$-algebra. The second matrix `[[1,u],[0,-1]]` is
involutory, and the triangularization follows solely from the root relation.
Therefore reducible and repeated-root cases are available: there is no
irreducibility, inverting $d$, or field assumption on $K$.

This matches the source Lemma 3.12's explicit two-root filtration and is a
useful input for local ordinary-Hilbert attachments. It does not construct a
Hida–Wiles point family, cofinal cusp congruence, fully marked Fitting member,
full-dual member, or DKSW unit. These remaining global steps must still be
built (R26–R27 now reduce which of those inputs are required).

## R30: selected-prime ideal and a constructed normalized divisor identity

`smx5gtn16/m8` sharpens R24's finite-field assembly into a selected-prime
[coefficient/ideal bridge](NormalizedBridge/RESULT.md). Its main theorem
`DKSW.NormalizedBridge.exists_unit_of_h10_integral_normalization` constructs a
unit with all four literal conclusions from the actual selected-prime (10), an
integral normalization, complete splitting, and the original Dirichlet data.
The coordinator independently rebuilt two small accepted dependencies, the
main file, and a complete signature inspection. All 13 bridge reports plus the
signature's recheck are standard (`M8_NORMALIZED_BRIDGE_OK`).

The proof constructs ambient `wordCoefficients` from an arbitrary integral
group-ring element and proves `layerWord_wordCoefficients`, with the correct
inverse coefficient indexing and zero on unrealized labels. A source-shaped
normalization therefore supplies all coefficient divisibility needed on real
layer labels; the previous free $\theta'$ and every-ambient-label assumptions
are gone.

The new `selectedPrimeIdeal` is an actual fractional ideal via the checked
ideal/divisor equivalence and has divisor exactly `single P 1`, with $P\notin T$
from the original $p\ne q$. The theorem then derives
`idealDivisorOff_one_sub_conj_normalized_selectedPrime`, so the previous
independent `hθdiv` input is no longer required. The ideal in h10 is this
selected ideal, not an arbitrary class representative. Full integrality,
complete-split stabilizer transport, actual Dirichlet values, all complex
characters, the profinite quotient and all four unit properties remain visible.

The remaining deep inputs are the genuine selected-prime h10 and global
normalization. This component constructs neither those, nor fully marked
Ribet/Fitting, nor full-dual input. It is a real normalization and
object-construction advance, not a proof of the general DKSW unit theorem.

## R31: finite Jacobi coefficients and the conditional Fourier boundary

`smx5gtn16/m5` has contributed two genuinely new analytic components to
[`ClassicalJacobi/`](ClassicalJacobi/ClassicalAnalysisResult.md), with 13
standard-axiom reports in its independent three-module replay.

`ClassicalFloorDiff.lean` proves, for an odd Dirichlet character and
$c.\mathrm{Coprime}(N)$,
$$\sum_a \chi(a)\,\mathrm{floorDiff}(c,a/N)
 = 2(c-\chi(c)^{-1}) \sum_a \chi(a)\,a/N.$$
The oddness supplies the factor two and the carry/fractional-representative
formula plus multiplication by the coprime unit supplies the inverse character
value. This gives the finite Jacobi-to-Bernoulli dictionary, not an assumed
special value at zero.

`ClassicalAbelBoundary.lean` uses bounded geometric-sum partials and
Dirichlet's test to prove the conditional limit on the unit circle, then
identifies it via Abel's theorem and slit-plane logarithm continuity. The
natural partial-sum form avoids claiming unconditional summability. Finally
`ClassicalSawtooth.lean` proves, for $0<a<1$,
$$\sum_{i<n}\frac{\sin(2\pi(i+1)a)}{i+1}\longrightarrow
\pi\left(\frac12-a\right),$$
with the exact slit-plane membership and $\arg(1-e^{2\pi ia})=\pi a-\pi/2$.
Its sign and normalizations match the complex logarithm's imaginary part.

This is meaningful classical infrastructure: it does not yet give
`sinZeta a 1`, `L(χ,0)` or the general `n=1,F=ℚ` theorem. The next required
analytic edge is identifying the `sinZeta a 1` continuation with the proved
conditional boundary limit. The depleted Dirichlet–Artin dictionary and
final $T$-congruence remain additional genuine inputs, not hidden in these
results.

## R32: one-real covariant Fitting to bounded full-ray dual annihilation

`smx5gtn16/m2` completes an additional normalized annihilation component in
[`NormalizedDualTransport/`](NormalizedDualTransport/RESULT.md). It appends
three new declarations to an identical private copy of the accepted Proposition
4.7 transport, leaving that original integrated file unchanged.
The independent rebuild has **five** standard-axiom reports (three new plus the
two original real-place transports), with a separate full-signature check.

`classProjection_support_smul` expands the genuine group-ring projection into
`Finsupp.sum` finite support. It avoids depending on a private enumeration or
`Fintype` instance from an older compilation. This is a useful interface
correction, not an analytic axiom.

`full_ray_character_sum_of_realPlace` begins with genuine annihilation on the
one-real, empty-finite-set assembled cone and proves that every minus character
from full `$S=\varnothing$` idelic ray classes into an arbitrary
`ℤ_[2]`-module kills the finite-support word. It uses the actual Proposition 4.7
injection, the genuine `(1+c)` correction, and
`apply_eq_zero_of_one_tmul_eq_zero`. There is no odd-primary surjectivity,
halving, or character-cofinality trick.

`full_ray_boundedDual_sum_of_mem_fitt` specializes this to genuine bounded
`rayClassDualMinus ... ℤ_[2]` full-ray minus characters, from an actual covariant
`algebraMap θ` Fitting member with its `Module.Finite` witness. It does **not**
assume DK13 full-dual membership and does not use `Away 2` or an odd guard.
The $\mathbb Z_2$ coefficients and bounded nature are genuinely retained.

The first residual edge is therefore now explicit: the old fully marked /
dyadic-finite-place-retaining normalized cone is not identical to this
one-real, empty-finite-set cone. A correct finite-place deletion/transpose/Euler
correction is still required, as is general nonsplit Ribet and DK13 input.
`smx5gtn16` has ended with seven accepted bounded directions, not a finished
DKSW paper or an unconditional unit theorem.

## R33: automatic physical saturation through depth $s+4$

`smx5n7aeg/m1` gives a concrete expansion of the complete restricted endpoint:
[`PhysicalSaturation/`](PhysicalSaturation/RESULT.md). The new proof has four
standard-axiom reports from the coordinator's compile, and a separate direct
inspection of `New.Parameters.q₁`, `New.towerDeg` and the older
`two_pow_dvd_q₁`.

The actual parameter identities are `q₁(s)=q₀·towerDeg(s)` and
`towerDeg(s)=3^(log_3 s+5)·2^s`. The parameter axiom `18480 ∣ q₀` gives
$2^4\mid q_0$, so their product is divisible by
$2^{s+4}$, three dyadic levels beyond the old uniform $2^{s+1}$ bound. This is
multiplication of genuine integer divisibility with `Nat.pow_add`; it is not
an inequality turned into divisibility or a substitute for Ribet.

Therefore
`dkswDyadicUnits_of_depth_le_stage_add_four` proves the original untouched
`DKSWDyadicUnits (P.E s) b` for **every** $b\le s+4$, by supplying that bound
to the already accepted `dkswDyadicUnits_of_saturated`. The full
`HasUnitSubStar` implication, smoothing/non-split primes, arbitrary completely
split prime, complex characters and smoothing congruence remain, and $u=1$
remains legitimate because R28 proves all such readings zero.

The separate scope theorem says nonsaturation forces $s+4<b$; it does not
claim every deeper or nonsaturated layer is nonsplit. This expands solved
physical cases, not fully marked Fitting, full-dual Strong BS, the general
classical case, or the whole paper.

## R34: conditional Hurwitz/Dirichlet relation and depleted Euler arithmetic

`smx5n7aeg/m4` adds seven new classical declarations in
[`ClassicalJacobi/ClassicalDirichletZero.lean`](ClassicalJacobi/ClassicalDirichletZero.lean).
The independent replay (`M4_CLASSICAL_ZERO_REPLAY_OK`) comprises eight accepted
`ClassicalFloorDiff` declarations plus all seven new ones, with standard
axioms only.

First, the odd Hurwitz functional equation at `s=1` yields
$\zeta_{\rm odd}(a,0)=\sinZeta(a,1)/\pi$, with the Gamma, sine and $2π$
factors evaluated rather than suppressed. Next,
$L(Φ,0)=-(∑_a Φ(a)\,\mathrm{val}(a))/N$ for every odd periodic $Φ$ and hence
for odd Dirichlet characters. Residue zero is zero by oddness and the constant
sum vanishes under negation, so the required endpoint is not substituted by
accident. Combining that formula with R31 gives the direct
$$\sum_a χ(a)\,\mathrm{floorDiff}(c,a/N)
 = -2(c-χ(c)^{-1})L(χ,0).$$
This is the actual Jacobi–Dirichlet normalization needed after R31.

The module also proves changeLevel preserves oddness and, for $M\mid N$,
$$\frac{-B_1(\mathrm{changeLevel}\ χ,N)}N
 = \frac{-B_1(χ,M)}M \prod_{p\mid N}(1-χ(p)),$$
where the Bernoulli sums are literally the corresponding negative sums of
residue values times their numerators. It uses the actual Dirichlet
`LFunction_changeLevel`, so nonprimitive-level Bernoulli sums and the factors
at primes already dividing $M$ are handled correctly.

The boundary is explicit: `hsin` is a precise sawtooth continuation premise,
not a hidden completed continuation proof. The separate ongoing `sinZeta`
argument must supply it, and the Artin–Hecke comparison and final smoothing
congruence are not supplied by this finite dictionary. This does not claim
completion of the general classical case.

## R35: the actual sinZeta continuation and unconditional Jacobi–Dirichlet formula

`smx5n7aeg/m3` closes the analytic gap after R31:
[`ContinuationResult.md`](ClassicalJacobi/ContinuationResult.md) proves
$\sinZeta(a,1)=\pi(1/2-a)$ for $0<a<1$. The coordinator independently rebuilt
all six classical modules, with 27 standard-axiom reports and a final successful
`M3_REPLAY_OK`.

`DirichletAbel.lean` proves a general continuity theorem for Dirichlet-like
series with bounded coefficient partial sums. Weight variation for
$1\le\sigma\le2$ is estimated by the mean value theorem as
$\|w_\sigma(i)-w_\sigma(i+1)\|\le 2(i+1)^{-2}$, uniformly in position. Abel
summation by parts expresses the original natural partial sums as an
absolutely controlled sum plus a negligible end term. Its dominated-convergence
argument yields right continuity at `σ=1`. For the positive sine coefficients,
geometric-sum bounds supply the needed bounded partial sums, and comparison with
Mathlib's absolutely convergent `sinZeta` representation for `σ>1` identifies
both analytic continuations. Differentiability at `s=1`, right continuity and
limit uniqueness conclude. There is no claim that the boundary sine series is
unconditionally summable.

The subsequent `ClassicalSinZetaJoin.lean` eliminates R34's `hsin`: odd Dirichlet
characters have the unconditional Bernoulli formula
$L(χ,0)=-(∑_a χ(a)\,\mathrm{val}(a))/N$, and the Jacobi formula becomes
$$\sum_a χ(a)\,\mathrm{floorDiff}(c,a/N)
 = -2(c-χ(c)^{-1})L(χ,0).$$
This is a real closed classical boundary dictionary, not a numerical substitution
or a renamed continuous-limit formula. Artin/Hecke comparison and the final
Jacobi-unit $T$-smoothing congruence are still not proved, nor is the general
DKSW unit theorem or the fully marked/full-dual arithmetic.

## R36: unramified local filtration and continuous characters after Lemma 3.12

`smx5n7aeg/m7` supplies the unramified part of the Lemma 3.11 construction in
[`AuxiliaryLocalFiltration/`](AuxiliaryLocalFiltration/RESULT.md), applying
R29's actual GL2 matrix to a genuine decomposition group. The coordinator's
independent replay `jmx5oy1dq` rebuilt both R29 and the new module in 7 m 49 s
with exit 0 at repository revision `39925d1`, under the locked Lean 4.36.0 and
pinned dependencies. Four axiom reports—the unchanged R29 matrix and three new
theorems—contain only the standard three axioms. The retained source is
byte-identical to the reviewed submission; see the component's
`Independent.replay.log`, `build/` and `sources.sha256`.

`exists_unramified_lowerTriangular_of_frobenius` proves that if a continuous
rank-two representation is trivial on inertia and has lower-triangular matrix
at one arithmetic Frobenius, the same basis is lower-triangular throughout the
actual decomposition group. It uses the local-Galois density of Frobenius
powers times inertia, a closed triangle condition and continuity. The diagonal
entries become two continuous unit-valued characters; the upper-left one is
trivial on inertia and has the prescribed Frobenius value.

`exists_unramified_lowerTriangular_of_minpoly` joins this to R29 over any
commutative coefficient algebra containing a root of the quadratic Frobenius
minimal polynomial. Irreducibility and invertibility of the constant term are
not added. `exists_ordinary_unramified_of_minpoly` then swaps the basis to give
the ordinary orientation `(1,0)=0`; its lower-right character is continuous,
unramified and has that root as its value at **every** arithmetic Frobenius.

This is an actual local Galois/group-theoretic step, not a renamed auxiliary
package. It retains the representation, quadratic-minimal-polynomial, root,
continuity and unramifiedness hypotheses, and does not handle the
ramified/Steinberg branch. It constructs no Hida–Wiles
`AuxiliaryHilbertPoint`, cofinal cusp congruence, `ConeArithmetic`, fully
marked Fitting member, full-dual member, or general `DKSWDyadicUnits` result.

## R37: exact integral normalization from dyadic data and analytic parity

`smx5n7aeg/m2` combines its new parity producer with `m6`'s integral-saturation
sources in [`IntegralNormalization/`](IntegralNormalization/RESULT.md). The
coordinator froze all seven dependency/new source files and independently
rebuilt them, followed by the new signature check, in 62 seconds. The four
reviewed build logs contain 12 standard-only axiom reports; the expanded main
statement retains the real Dirichlet hypotheses and the actual dyadic factor
$\delta$. See `build/` and `Sources.sha256` in the component directory.

For $n=[E^+:\mathbb Q]\ge2$ and the original smoothed Dirichlet data,
`one_add_conj_mul_inverseClassTheta_eq_zero` proves
$(1+c)\operatorname{inverseClassTheta}(\theta)=0$ in the **integral** group
ring. Coefficients are compared as $a_t+a_{ct}$, and the genuine odd
Dirichlet/trivial-zero theorem supplies $a_{ct}=-a_t$. No separate parity
premise is introduced.

`exists_exact_layerWord_normalization_of_dyadic_of_dirichlet` consumes R25's
$\delta\,2^{n-1}=\operatorname{algebraMap}(\Theta)$, but now produces an
integral $\varepsilon$ satisfying both $\operatorname{map}([\varepsilon])=\delta$
and
$$((1-c)\varepsilon)2^{n-2}=\operatorname{layerWord}(\theta)$$
in $\mathbb Z[G]$. The saturation uses an explicit orbit basis and
$\mathbb Z\cap2^k\mathbb Z_2=2^k\mathbb Z$. The remaining quotient correction is
removed only with the proved parity and cancellation of the integer scalar two.
A separate augmentation obstruction confirms that arbitrary quotient equalities
do not justify this integral conclusion.

This supplies the normalization premise for the actual selected-prime bridge,
not its independent equation (10). It constructs no covariant Fitting member,
no fully marked member, no full-dual member and no unit.

## R38: unbounded full-dyadic annihilation from the one-real covariant member

`smx5n7aeg/m8` adds [`FullDyadicDual/`](FullDyadicDual/RESULT.md), consuming
exactly R32's one-real, empty-finite-set covariant Fitting premise. The
coordinator's independent replay rebuilt the unchanged upstream dual source,
R32 transport and all new modules plus their signature inspection in 10 m 33 s.
The stipulated 26 axiom reports contain only the standard three axioms.

For every unbounded anti-invariant `Q/Z`-character $f$ of the actual full
$S=\varnothing$ idelic ray-class group,
`one_tmul_fullDualWord_eq_zero_of_mem_fitt` proves
$$1\otimes_{\mathbb Z}\operatorname{fullDualWord}(\theta,f)=0$$
in the scalar extension to $\mathbb Z_2$. Its word is the literal finite
$\theta.coeff.support$ sum of precompositions by `fullAutRayAction`; there is no
depth bound and no odd-prime guard.

The proof first shows that these actual twists commute with `fullStar`, so the
word remains anti-invariant. Projection of a $2^B t$-torsion character to its
$2^B$-primary component converts it to the literal bounded dyadic input of R32.
If the projected word vanishes, the complementary odd factor kills the original
character. R13's exact dyadic kernel then gives the tensor-zero conclusion
**without bounding the character's depth**; this is not just the finite-depth
statement repeated under another name.

The result is deliberately weaker than Fitting membership on the full dual and
does not produce the remaining `AwayTwo` or `DK13LayerStatement` input. Its
covariant one-real Fitting member, the finite-marked-place deletion and the
actual normalized unit are still missing. The general DKSW theorem remains open.

## R39: Euler-factor deletion of one Selmer Galois orbit

`smx5n7aeg/m5` proves a new integral finite-orbit correction in
[`SelmerOrbitDeletion/`](SelmerOrbitDeletion/RESULT.md). The independent frozen
replay compiled the module in 4 seconds with eight standard-only axiom reports.

For the genuine Selmer short exact sequence associated to removing one Galois
orbit, `fitt_largeSel_eq_smallSel_mul_sub_one` proves
$$\operatorname{Fitt}_{\mathbb Z[G]}(\operatorname{Sel}_{S,T})
 =\operatorname{Fitt}_{\mathbb Z[G]}(\operatorname{Sel}_{S_0,T})
   (\sigma-1),$$
where the orbit has cyclic stabilizer $\langle\sigma\rangle$. The first module
computation identifies $\operatorname{Fitt}_0\mathbb Z[G/H]$ with $(\sigma-1)$,
not merely an annihilator inclusion. An explicit coset/function representation
equivalence supplies the kernel of the actual `removedPlaceMap`/`shrink`
sequence; no unsupported injection between covariant cones is assumed.

Consequently `exists_mem_fitt_smallSel_of_mem_fitt_largeSel` produces, from a
large-Selmer member $\theta$, an actual small-Selmer Fitting member $\delta$
with $\delta(\sigma-1)=\theta$. It only extracts a factor from an ideal product;
it does not divide in the group ring. An arbitrary square presentation of the
small module, finite `T`, one-orbit transitivity and finite-module instances
remain explicit inputs.

This is a new transposed Selmer-side step toward the marked-place boundary, not
the earlier covariant Fitting inclusion. Iterating several orbits and extending
the result to the dyadic-minus coefficient ring remain. It does not yet produce
the normalized one-real Fitting member, full-dual input, or a DKSW unit.

## R40: same-representative h10 and a conditional selected-prime unit

`smx5n7aeg/m6` finishes the normalized integral-repair chain in
[`SelectedPrimeNormalizedProducer/`](SelectedPrimeNormalizedProducer/RESULT.md).
The coordinator independently rebuilt all nine implementation/check modules
and checked all axioms and the expanded principal signature in 1 minute. The
three integral-lift sources are byte-identical to R37's independently replayed
`m6deps` and are not counted as a second new lift.

`exists_principal_correction_of_dyadic_normalization` fixes the integral
representative supplied by saturation. It requires genuine dyadic and
`Localization.Away 2` annihilation on **that same representative** and the same
two-stage class quotient, then returns an unquotiented
$\varepsilon\mathbin{\bullet}x=z+(1+c)\mathbin{\bullet}a$ together with
$\operatorname{map}([\varepsilon])=\delta$ and the exact integral quotient
normalization. Injectivity of the orbit-coordinate base change makes the
$(1-c)$ action independent of the integral representative, so the same chosen
representative can be used for both h10 and the normalization.

`DKSW.IntegralLift.SelectedPrime.exists_unit_of_normalized_dyadic_and_awayTwo`
then specializes this at the actual `selectedPrimeIdeal`, extracts a genuine
smooth field unit from its principal correction, and applies R30's checked
analytic/coefficient bridge. Subject to the still-visible `hδ`, `hθodd`, `h₂`,
`haw`, complete splitting and original Dirichlet inputs, the conclusion is the
literal four-clause selected-prime unit statement. This is neither the
unconditional general DKSW statement nor the requested ERH/rank conclusion.

All eight bounded directions of `smx5n7aeg` have now been independently checked
and accepted. Their solved status is scoped to those components. The principal
remaining work is genuinely deep: the nonsplit normalized covariant Fitting
source on the one-real cone, the multiple-orbit/dyadic-minus extension of R39,
a genuine full-dual Strong Brumer–Stark input, and the actual selected-class
scalar relations `h₂` and `haw`. The classical final congruence also remains.
None of these is discharged merely by constructing an integral representative
or by having the conditional four-clause endpoint.

## R41: finite multiple-orbit Selmer deletion

`smx5q390f/m6` extends R39 to an arbitrary finite chain of actual integral
Selmer place deletions in
[`SelmerMultipleOrbitDeletion/`](SelmerMultipleOrbitDeletion/RESULT.md). The
coordinator independently rebuilt the byte-identical R39 dependency, the new
module and its expanded signatures, with 12 standard-only axiom reports.

For a decreasing chain $S_0\supseteq\cdots\supseteq S_n$, if every removed set
$S_k\setminus(S_{k+1}\cup T)$ is a transitive orbit with cyclic stabilizer
$\langle\sigma_k\rangle$, then
$$\operatorname{Fitt}_{\mathbb Z[G]}(\operatorname{Sel}_{S_0,T})
 =\operatorname{Fitt}_{\mathbb Z[G]}(\operatorname{Sel}_{S_n,T})
   \left(\prod_{k<n}(\sigma_k-1)\right).$$
A genuine square presentation of the next smaller module is supplied at every
stage, with an individual index type. `fitt_initialSel_eq_terminalSel_mul_span_prod`
is the ideal identity; `exists_mem_fitt_terminalSel_of_mem_fitt_initialSel`
takes any initial member $\theta$ to an actual terminal member $\delta$ with
$\delta\prod_k(\sigma_k-1)=\theta$, without division or cancellation.

All orbit representatives, stabilizers and presentations are indexed only by
`Fin n`, so no phantom representatives or presentations are demanded beyond
the terminal stage. The empty chain correctly has unit Euler product. The proof inducts through the real Selmer removed-place/shrink exact sequence
and uses only ideal-product identities. It does not yet construct those square
presentations, apply dyadic-minus base change, identify the terminal module
with the one-real covariant cone, or provide any full-dual/unit conclusion.

## R42: ramified and special-inertia ordinary local filtration

`smx5q390f/m2` extends R36 to nontrivial inertia in
[`RamifiedLocalFiltration/`](RamifiedLocalFiltration/RESULT.md). The independent
replay (`jmx5qub7u`, 8 m 28 s including lock waiting) rebuilt R29, R36, the
new module and all expanded signatures, yielding ten standard-only axiom
reports.

Given a fixed basis in which all inertia matrices are lower triangular with
upper-left entry one, `exists_ramified_lowerTriangular_of_frobenius` extends a
lower-triangular Frobenius matrix through the actual decomposition group.
The lower-left and lower-right inertia entries are not assumed trivial.
It constructs two continuous diagonal characters and makes the upper-left one
unramified. `exists_ordinary_ramified_of_frobenius` then gives the swapped
ordinary quotient, its prescribed value at every arithmetic Frobenius and the
matrix identities, without any global unramifiedness assumption.

When both diagonal inertia entries are one,
`exists_steinberg_inertia_cocycle_of_frobenius` retains the continuous
off-diagonal coefficient $\beta$. It proves
$$\beta(gh)=\beta(g)\eta(h)+\xi(g)\beta(h),$$
with $\eta=\xi=1$ on inertia and $\beta(gh)=\beta(g)+\beta(h)$ on inertia products.
This captures nontrivial unipotent inertia and its cocycle rather than forcing
the representation to be semisimple or unramified.

The common fixed basis, with its Frobenius and inertia matrix hypotheses,
remains an input. In the paper's ramified level case this input comes from
Carayol/local Langlands and Steinberg theory; those existence theorems and the
`AuxiliaryHilbertPoint` are still not constructed.

## R43: dyadic-minus base change of Selmer deletion

`smx5q390f/m3` transports the R39 one-orbit identity to actual extended
coefficient modules in
[`DyadicMinusSelmerDeletion/`](DyadicMinusSelmerDeletion/RESULT.md). Independent
replay `jmx5qub9c` rebuilt R39, the new module and expanded signatures, with
all 18 stipulated axiom reports containing only the standard three axioms.

For any commutative $\mathbb Z[G]$-algebra $R'$, its base-changed Fitting ideal
on $R'\otimes_{\mathbb Z[G]}\operatorname{Sel}$ is handled by the checked
`New.Selmer.fitt_baseChange`, not by tensoring the short exact sequence. No
flatness or dyadic direct-factor split is asserted. Explicit unit multipliers
prove $\operatorname{span}(\sigma-1)=\operatorname{span}(1-\sigma^{-1})$,
giving the inverse-Frobenius normalization of Lemma 2.5 without cancellation.

The theorem `exists_mem_fitt_baseChange_smallSel_of_mem_fitt_largeSel` accepts
any member $\theta:R'$ of the large base-changed Fitting ideal; $\theta$ need
not be an integral lift. It returns an actual $\delta:R'$ on the smaller
extended module with $\delta(1-\sigma^{-1})=\theta$. The literal specialization
to `minusGroupRing ℤ_[2] G c` uses its original `minusScalarAlgebra` and accepts
the R32-style image `algebraMap θ` on the large Selmer module.

This supplies part of the dyadic-minus marked-place arithmetic alongside R41.
It does not by itself construct presentations, identify the Selmer modules with
R32's covariant `AssembledModule`, identify arithmetic Frobenius, supply the
norm-weighted second Euler factor, or produce a global covariant/full-dual
Fitting input, `h₂`/`haw`, or a unit.

## R44: classical ordinary attachments to the auxiliary Hilbert package

`smx5q390f/m7` gives a new arithmetic reduction in
[`ClassicalAuxiliaryPoint/`](ClassicalAuxiliaryPoint/RESULT.md). Coordinator
replay of both modules and the expanded signatures succeeded, with seven
standard-only axiom reports; no additional target representation is supplied.

`charpoly_at_frobenius_of_classical` uses an actual ordinary Hilbert
representation's trace and determinant clauses, together with the
Artin-reciprocity diamond evaluation and the cyclotomic Frobenius evaluation
$v.q$, to prove its characteristic polynomial
$$X^2-C(a_v)X+C(\operatorname{rayWeight}\eta(v)\cdot(v.q)^{k-1})$$
at a good place. `auxiliaryHilbertPoint_of_classical` then extracts the
unramifiedness, good polynomial and ordinary local data from the standard
ordinary attachments at each auxiliary classical point. Compact Hecke
separation, ray-character/determinant compatibility and common oddness are
still explicit inputs. The resulting target-free package is precisely the
`StabilizedAuxiliaryInput` consumed by R27.

The downstream `ideal_eq_of_cone_cusps_classical` and
`polynomial_mem_fitt_of_classical` apply this to the actual cyclic layer,
giving the determinant/Stickelberger ideal equality and the Selmer Fitting
sup ideal membership, without any `p ≠ 2` guard. A genuine
`ConeArithmetic` and its cofinal cusp input are retained. This does not prove
the ordinary Hida–Wiles representations from Hilbert modular forms, construct
those remaining cone/cusp data, or identify the Selmer module with the fully
marked cone or a full-dual/unit input.

## R45: the transpose-cokernel exact core of Lemma 4.21

`smx5q390f/m1` supplies the integral homological core of Lemma 4.21 in
[`Lemma421Transpose/`](Lemma421Transpose/RESULT.md). An independent frozen
replay rebuilt its implementation and expanded principal signatures, with
ten standard-only axiom reports.

For an exact sequence $0\to U\to V\to Q\to 0$ and a map $k:Q\to B$,
`localCokernelMap` is the explicit map induced by precomposition with $q$
between the literal integral transpose cokernels. `transposeProjection`
describes the quotient restriction from the larger transpose cokernel to
$\operatorname{Hom}_{\mathbb Z}(U,\mathbb Z)$. The combined theorem
`shortExact_localCokernelMap_transposeProjection_of_free` proves
$$
0\longrightarrow \operatorname{coker}(k^\vee)
 \longrightarrow \operatorname{coker}(q^\vee\circ k^\vee)
 \longrightarrow \operatorname{Hom}_{\mathbb Z}(U,\mathbb Z)
 \longrightarrow 0
$$
in the explicit quotient-form sense: left injectivity, middle exactness and
right surjectivity. Injectivity follows from surjectivity of $q$; exactness
descends a functional killing $U$ through $Q$. Freeness of $Q$ supplies
projectivity and the left split needed for right surjectivity.

This is not merely a scope note or an existing Ext API repackaged: the direct
cokernel descent and dual splitting arguments are newly compiled declarations.
The separate identification with $\operatorname{Ext}^1(N,\mathbb Z)$ or the
torsion Pontryagin dual is still not done, nor is a CM/Selmer instantiation.
It supplies no new covariant Fitting member, full-dual input or unit theorem.

## R46: cyclotomic Artin–Dirichlet comparison with exact modulus depletion

`smx5q390f/m8` proves the classical rational cyclotomic comparison in
[`ClassicalCyclotomicArtin/`](ClassicalCyclotomicArtin/RESULT.md). The coordinator
independently rebuilt the six accepted analytic prerequisites, the three new
modules and the expanded signatures. All 47 axiom reports contain only the
standard three axioms.

For any $M\ne0$ and nontrivial $\psi:(\mathbb Z/M\mathbb Z)^\times\to\mathbb Q/\mathbb Z$,
the new `cyclotomicQZChar` and `cyclotomicDirichletCharacter` do not require
primitivity or faithfulness. `modulusPlaces` is exactly the finite set of
places containing $M$. The theorem
`artinDepletion_mul_artinHeckeL_zero_eq_dirichlet` proves that the primitive
Artin value multiplied by all these places' Euler correction factors equals
the corresponding Dirichlet $L$-value at zero, at the **same possibly
imprimitive modulus**. It is not an equality of an undepleted primitive
Artin value with an arbitrary imprimitive series.

The local argument shows that at $v\mid M$ the Dirichlet coefficient vanishes;
at $v\nmid M$ it equals the actual Artin Frobenius evaluation, using the
cyclotomic Frobenius theorem. `eulerProd_erase` and the rational Hecke recovery
then prove the real identity for $x>1$. Both are analytically continued to
zero by the identity principle on $\mathbb C\setminus\{1\}$, using an explicit
sequence approaching $2$. The regular Artin definition has an $(s-1)$ factor in
its principal case, while nontrivial $\psi$ excludes that pole.

`depletedCyclotomicArtinL_zero_eq_bernoulli_sum` and
`sum_mul_floorDiff_eq_neg_two_mul_mul_depletedCyclotomicArtinL` combine this
with the unconditionally accepted R35 dictionary, retaining oddness, level,
coprime $c$ and the factor $-2(c-\chi(c)^{-1})$. This closes the Artin/Bernoulli/
Jacobi comparison segment of $F=\mathbb Q,n=1$, but not the final
$T$-smoothing congruence, construction of the classical Brumer–Stark unit,
or fully marked/full-dual inputs for the general theorem.

## R47: normalized selected-prime dyadic annihilation from the one-real cone

`smx5q390f/m5` connects R32's one-real covariant Fitting member to R40's
literal selected-prime `h₂` in
[`SelectedPrimeDyadic/`](SelectedPrimeDyadic/RESULT.md). Coordinator replay of
its implementation and all four expanded principal signatures had 12
standard-only axiom reports.

The proof recovers the genuine full-ray, $S=\varnothing$ annihilation from
`hfit`; it does not substitute R38's bounded or unbounded characters for that
class relation. It expands the transported fractional-ideal group-ring action
into the same signed full-ray Galois twists and identifies conjugation with
the actual divisor star.

`exists_not_two_dvd_selectedPrime_correction_of_groupRing` then pulls the
full-ray selected-prime correction through `idealDivisorOffEquiv`, retaining
both the representative difference and the principal ideal correction to obtain
$$m(\theta\mathbin{\bullet}x)=z+(1+c)\mathbin{\bullet}a,\qquad 2\nmid m.$$
Both `selectedPrime_one_tmul_eq_zero_of_mem_fitt` and
`normalizedIntegralLift_one_tmul_eq_zero_of_mem_fitt` then give the literal
R40 dyadic tensor annihilation on the actual two-stage fractional-ideal minus
class. The second uses the same normalized integral representative throughout
`hδ` and `hfit`; no integral representative is silently replaced.

Consequently `exists_unit_of_normalized_realPlace_fitt_and_awayTwo` supplies
R40's four literal selected-prime unit clauses without an `h₂` hypothesis.
The covariant `hfit` and normalization data remain deep inputs, while the
same-representative `haw`, complete splitting and analytic inputs are still
explicit. This closes the selected-prime **dyadic transport** edge only. It
does not produce the nonsplit covariant Fitting source, place-delete to it,
the full-dual/Away2 relation, a general DKSW unit, or the final classical
smoothing congruence.

## R48: full-dual Fitting transfer through a genuine square presentation

`smx5q390f/m4` moves the covariant–full-dual boundary forward in
[`FullDualFitting/`](FullDualFitting/RESULT.md). The coordinator rebuilt all
six retained R23 sources, the three new modules and all expanded signatures.
The resulting 26 retained and 19 inspected axiom reports contain only the
standard three axioms.

For a finite integral $G$-module $N$ whose exponent is $d$, the new
`pontryaginDualEquivQZ` is a genuine $\mathbb Z[G]$-linear equivalence between
the transpose library's finite-coefficient `PontryaginDual` and AwayTwo's
entire `Q/Z` contragredient. The library transpose computation therefore yields
$$\operatorname{Fitt}_{\mathbb Z[G]}(N^\vee)
 =\operatorname{Fitt}_{\mathbb Z[G]}(N)^\#,$$
with the inverse-precomposition action and no bounded-character quotient.

The new minus-ring involution descends $g\mapsto g^{-1}$ because $c^2=1$, and is
compatible with the integral scalar map. Combined with Fitting base change,
`mem_fitt_fullRayDual_of_mem_fitt_fullRayClass_of_square` proves that, on the
actual `fullRayClassRepresentation`, a given square presentation and a covariant
Fitting member $\theta$ in the Away(2) minus ring produce the **genuine full-dual
Fitting member** $\theta^\#$. This instantiates the exact premise kept abstract
in R23, not R38's annihilation statement. Its companion theorem closes the
acceptance-replayed AwayTwo tensor-zero consequence without globally asserting
the old `DK13LayerStatement`.

All eight members of `smx5q390f` have now supplied accepted bounded components.
This is not the unconditional Strong–Brumer–Stark theorem. It does not construct
the required square presentation or the covariant integral ray-class member,
identify that member with R32's one-real `AssembledModule`, or supply the
corresponding selected-prime `haw`/normalized analytic unit. The next genuine
arithmetic gaps are exactly those inputs, then the classical smoothing congruence
and the endpoint assembly, not another annihilation-versus-dual wrapper.

## R49: conditional covariant Fitting membership on the actual layer Selmer module

`smx5td7ba/m6` turns R44's quotient Fitting statement into genuine
coefficient-ring membership in
[`CovariantSelmerFitting/`](CovariantSelmerFitting/RESULT.md). The coordinator
independently rebuilt both R44 sources and the new implementation/signature,
obtaining eight principal plus eight repeated standard-only axiom reports.
The cached `BrumerStarkTheta` orientation dictionary is explicitly disclosed.

The new general lemma `mem_fitt_baseChange_of_mem_sup_ker` moves a member of
$\operatorname{Fitt}_R(M)+\ker f$ to the actual base-changed module.
It performs no cancellation and assumes no flatness. Evaluating
$X\mapsto D.generator$ has kernel exactly $(X^{D.order}-1)$, so R44's sup ideal
disappears under the honest coefficient quotient. This proves
`thetaSharp_mem_fitt_groupRing_baseChange_of_classical` at every prime,
including $p=2$, on the literal $D.selmer$, without a separate split-layer
hypothesis.

The map `selmerCoefficientMap` transports this to the actual full-layer
dyadic-minus coefficient ring. Its kernel again equals the cyclicity ideal,
and the selected polynomial is identified with
`groupRingInvolution(dkClassWord D)` using the proved analytic dictionary. Hence
`inv_dkClassWord_mem_fitt_fullMinusRing_baseChange_of_classical` gives a genuine
covariant Fitting membership, conditional on actual `ConeArithmetic`, tame cusps,
`StabilizedClassicalInput`, and `HasUnitSubStar` for the analytic class-word
comparison. It constructs none of those deep families.

Orientation is checked separately in
`minusEquiv_inverseClassTheta_two`: the raw `inverseClassTheta` used by R40/R47
maps to `thetaSharp#`, whereas the new polynomial maps to `thetaSharp`. No
normalized hfit, full-ray identification, selected-prime `h₂`/`haw`, or
R48 input is asserted by simply quotienting the ideal. That remaining module
identification and normalization work is the next real step.

## R50: selected Jacobi-layer unit orders under complete splitting

`smx5td7ba/m3` supplies actual Jacobi-layer units and their normalized selected
orders in
[`JacobiLayerSelectedValuation/`](JacobiLayerSelectedValuation/RESULT.md).
The coordinator independently rebuilt the two accepted Jacobi prerequisites,
the three new modules and their signatures; all 23 axiom reports contain only
the standard three axioms.

For a closure place over the rational prime, if the layer place has ramification
index and inertia degree one over $\mathbb Q$, the decomposition group lies in
the layer-fixing subgroup and `ordRat` on the layer equals the rational one.
Consequently `neg_log_valuation_jacobiLayerUnit_of_degree_one` gives
$-\log(v(u))=\operatorname{floorDiff}(c,a\mathbin{\bullet}x)$ for some $a$.
At the base place,
`neg_log_valuation_jacobiLayerUnit_at_base` gives precisely
$-\log(w(u))=\operatorname{floorDiff}(c,x)$ without an orbit multiplier.

`modEq_one_of_layer_degree_one` proves $p\equiv1\pmod{\ell^b}$ when the
modulus is unit at the chosen place. Every $\ell^b$-root of unity is in the
literal layer, and Frobenius fixes it under the stated splitting conditions;
no auxiliary global congruence is postulated. Constructively calling
`exists_isJacobiFamily` then returns a true `jacobiLayerUnit` with unit complex
norms and valuation one at the specified off-$p$ places, not merely a field
element with a claimed valuation formula.

A checked level-eight specialization constructs a unit in
`layerField 2 E 3` with selected normalized order exactly $-1$. This controls
one genuine local degree-one layer unit, not all character sums, arbitrary
ramification, final smoothing or the general DKSW/unit statement.

## R51: cyclotomic orbit-smoothing with an explicit Euler factor

`smx5td7ba/m2` constructs a genuine smoothed Jacobi unit in
[`ClassicalSmoothing/`](ClassicalSmoothing/RESULT.md). Its independent replay
rebuilt all 14 required modules without the accepted R46 object directory and
obtained 61 standard-only axiom reports, plus five expanded signatures.

For a Jacobi family at level $qM$ with $M\mathbin{\bullet}x=0$, define
$$U_x=\prod_{b\in\mathbb Z/q\mathbb Z}J(x)/J(x+b/q).$$
The multiplicativity and reindexing of this whole product under a cyclotomic
character prove that it lies in the **actual rational cyclotomic field**
$Q(\mu_M)$. No root-of-unity correction from a distribution relation is used.

The new `ordRat_smoothedJacobi` computes exactly
$$q\,\operatorname{floorDiff}(c,x)-
  \operatorname{floorDiff}(c,q\mathbin{\bullet}x),$$
using the accepted distribution identity. Descended finite-place statements
retain a shared translate across the relevant place orbit. For suitable $q$
with $q\mid p-1$, the same construction is a principal unit above $q$, giving
$v(U-1)<1$; it also has unit complex norms and valuation one at the stated
other places. The local proofs are transferred using real `IsPlaceOver`
equivalences, not ambient valuation notation.

On the analytic side, multiplication by $q$ reindexes the residue variable by
a unit and therefore produces $\chi(q)^{-1}$. Combining with R46 gives
$$\sum_a\chi(a)\big(qd_c(a)-d_c(qa)\big)
 =-2(q-\chi(q)^{-1})(c-\chi(c)^{-1})
  \operatorname{depletedCyclotomicArtinL}(\psi,0),$$
for nontrivial odd $\psi$ and the stated coprimality conditions. The Jacobi
parameter factor $c-\chi(c)^{-1}$ is not omitted, and the modulus remains the
chosen, complete-depletion modulus with no primitive/faithful requirement.

Remaining work is the connection to selected-prime/layerEulerReading,
prescribed CM subextensions and their orbits, and the final classical or general
Brumer–Stark endpoint. No covariant Fitting or full-dual input follows by
relabeling this unit.

## R52: selected-prime normalized Away(2) from full-ray covariant data

`smx5td7ba/m4` carries R48's full-dual consequence back to the actual selected
fractional ideal in
[`SelectedPrimeAwayTwo/`](SelectedPrimeAwayTwo/RESULT.md). The independent
replay rebuilt the six R23 sources, all three R48 modules, R47 and its five
expanded principal signatures, giving 47 standard-only axiom reports. All
other cached inputs are separately registered in `CACHE_ACCOUNTING.md` rather
than presented as freshly redeveloped mathematics.

The exact Away(2) scalar-extension kernel first gives a power-of-two smooth
principal correction, preserving the actual full-ray signed Galois expansion and
divisor-star. It is then pulled through `idealDivisorOffEquiv`; the principal
differences identifying the group-ring action and complex conjugation are
explicitly retained. For selected fractional-ideal $x$ this is
$$2^N(\theta\mathbin{\bullet}x)=z+(1+c)\mathbin{\bullet}a,$$
with $z$ in the genuine ray-principal submodule of group action.

Consequently, `selectedPrime_one_tmul_eq_zero_of_covariant_fitt_square` and
`normalizedIntegralLift_one_tmul_awayTwo_of_covariant_fitt_square` give R40/R47's
literal selected-prime Away(2) tensor-zero `haw`, on the same selected
two-stage minus class and unchanged normalized integral representative. There
is no second involution: R48 transforms $\theta$ to $\theta^\#$ on the dual but
then annihilates by the original $\theta$ on the original full ray module.

The square presentation, finiteness instances and covariant Fitting member
remain explicit inputs. R49's covariant Selmer member is not silently
identified with the full-ray class, R38 is not used, and neither `hfit` nor a
general unit is constructed. The next task remains such arithmetic production,
including an exact module/normalization match, not another dual annihilation
wrapper.

## R53: abstract presentation, Ext and torsion-dual identification

`smx5td7ba/m1` completes the abstract homological boundary left by R45 in
[`Lemma421Duality/`](Lemma421Duality/RESULT.md). Independent rebuilding of the
R45 source and all new modules yielded 28 standard-only axiom reports. Every
`.lean` file in the supplied archive matches the working source used in review.

For injective $k:Q\to B$ with $B$ free, the presentation's actual connecting
homomorphism proves
$$\operatorname{transposeCoker}(k)
 \simeq_{\mathbb Z}\operatorname{Ext}^1(B/\operatorname{range}k,\mathbb Z),$$
where `Ext` is Mathlib's derived-category Ext. The kernel is exactly the
restriction image of $k$. For every torsion abelian group $N$, the genuine
sequence $0\to\mathbb Z\to\mathbb Q\to\mathbb Q/\mathbb Z\to0$ gives
$\operatorname{Ext}^1(N,\mathbb Z)\simeq+\operatorname{CharacterModule}(N)$;
torsion kills $\operatorname{Hom}(N,\mathbb Q)$ and $\mathbb Q$ is injective.
The finitely generated case identifies this with exactly $N_{\mathrm{tors}}$
by freeness of the quotient.

Finally, `shortExact_torsionDualSelmerMap_transposeProjection` gives the left
term as the literal `CharacterModule (AddCommGroup.torsion N)` and transports
the genuine R45 left injectivity, middle exactness and right surjectivity
through this equivalence. This closes the **abstract** Ext/torsion-dual step
of Lemma 4.21. It still must be instantiated with the actual CM Selmer
presentation; it supplies no covariant Fitting member, full-dual member or
selected-prime unit.

## R54: finite-chain base change and exact one-real residual replacement

`smx5td7ba/m5` proves two independent finite-place and assembled-module
components in
[`OneRealPlaceReindex/`](OneRealPlaceReindex/RESULT.md). The coordinator rebuilt
R39, R41 and R43 from source, plus the new modules and expanded signatures;
all 39 stipulated axiom reports contain only the standard three axioms.

`fitt_baseChange_initialSel_eq_terminalSel_mul_span_inverseEulerProd` transports
R41's finite-chain Fitting identity to any commutative $\mathbb Z[G]$-algebra.
The deletions use actual Selmer modules and the genuine stage-specific square
presentations, not tensoring the short exact sequence or requiring flatness.
The separate induction converts $\prod(\sigma_k-1)$ to
$\prod(1-\sigma_k^{-1})$ by the explicit unit multipliers of R43.

`exists_mem_fitt_baseChange_terminalSel_of_mem_fitt_initialSel` accepts an
arbitrary initial member $\theta:R'$, with no integral lift required, and
returns a genuine terminal member multiplied by that Euler product to $\theta$.
Its literal `minusGroupRing ℤ_[2] G c` specialization uses the R32-style
`algebraMap` element and the real dyadic-minus tensor module.

Independently, `oneRealResidualNablaEquiv` constructs a genuine
$\mathbb Z[G]$-linear equivalence between the two Unit-indexed local-global
squares whose coefficients are, respectively, the native localized residual
coefficient and R32's actual `rayResidualCoefficient w q`. It uses the same
literal global/local fundamental cocycles, and a proved residual-range equality,
not a module invented from an arbitrary matrix. The one-real orbit unique
result identifies the actual distinguished real place, not merely an
unidentified conjugate. `fitt_oneRealNative_eq_fitt_oneRealFundamental` and its
arbitrary-coefficient counterpart preserve the corresponding Fitting ideals.

These are the exact residual-replacement and generalized deletion packages.
They do not establish the full marked-roster to one-real/empty-finite-set
transport, identify `selRep` with that covariant cone, construct `hfit`, or
produce normalized `haw` or a unit.

## R55: full-ray dual Fitting membership from the actual Selmer module

`smx5td7ba/m8` gives an arithmetic alternative to R48's square-presentation
requirement in [`FullRaySelmer/`](FullRaySelmer/RESULT.md). The frozen
independent replay rebuilt all seven retained dependency files and the new
source and inspection modules, with 14 principal reports each containing
exactly the three standard axioms. No retained `.olean` was reused.

For the genuine raw layer Selmer representation with full layer-group action,
`fullRayClassProjBaseChange` maps into the literal whole $\mathbb Q/\mathbb Z$
contragredient of `fullRayClassRepresentation`. A finite, nonzero modulus
comes from the actual ray-class exponent theorem. The finite-coefficient
character dictionary is onto, and its group-ring covariance is checked on
representatives. No bounded character depth or replacement module is used.

The key input `exists_fullRayClassProj_sub_conj` constructs, for every
full-dual character $f$, a raw Selmer preimage of $f-cf$. This is the existing
`exists_classProj_eq` identity transported through the full-dual dictionary.
On the minus quotient $[f-cf]=2[f]$, and two is a unit in
`Localization.Away 2`. Hence the coefficient comparison and actual Away(2)
base change are both surjective, **including $\ell=2$**, by a proof rather than
an odd-prime guard.

Consequently, `fitt_selmer_le_fullRayDual` proves the inclusion by the checked
surjection theorem, not by confusing annihilation with Fitting membership.
`mem_fitt_fullRayDual_of_normalized_selmer` sends the inverse-Stickelberger
word to the literal full-dual Fitting ideal, and
`one_tmul_fullRayClass_of_normalized_selmer` reaches the unchanged R23
Away(2) endpoint. The additional `selmerMinusEquiv` and its generator theorem
identify the norm image and the real cyclic action with the actual `Sel.Minus`
underlying `D.selmer`.

This still takes a normalized Fitting member on the Selmer module as input:
it does not manufacture the fully marked source, identify that module with
R32's one-real `AssembledModule`, or supply the normalized integral lift and
selected-prime `haw`. It is nevertheless a genuine alternative route: no
ray-class square presentation is asserted or required.

## R56: selected dyadic Nabla–Ribet Fitting equality

`smx62h1pg/m3` completes the selected same-module assembly in
[`SelectedNabla/`](SelectedNabla/RESULT.md). Under genuine supplied
Ribet/ordinary inputs it proves on the literal dyadic `markedEmpty` square
that
$$\operatorname{Fitt}_A(A\otimes_{\mathbb Z[G]}\nabla)
 =(\operatorname{inverseClassTheta}(\theta_{\rm empty})),$$
where $A$ is the full dyadic minus ring, not a supported or replacement order.

The ordinary-congruence theorem invokes the actual
`fitt_nabla_le_of_ordinary_congruence` on this square: the internal
`ribet_nabla_baseChange` constructs the surjection from the stated Artin and
local-snake data, so the source Fitting inclusion is not added as a premise.
The subsequent analytic comparison uses exactly that same square and
representative. A second theorem handles an already supplied Ribet surjection.

This is a conditional same-module Theorem 2.14 component, not unconditional
arithmetic. N/kappa, Artin/local data, ordinary readings, analytic evaluation
and the square presentation remain explicit. Character-component-to-full-ring
conversion, fully marked to one-real deletion, normalized lifts and units
remain open. No alternative R49/R55 module or word is silently substituted.

The coordinator independently rebuilt all four new modules in 358.106 seconds.
All 12 axiom reports use only standard axioms. Retained upstream cache use is
accounted for separately. See [the verification record](SelectedNabla/VERIFICATION.md),
`SelectedNabla/logs/` and `SelectedNabla/coordinator-replay.stdout.log`.

## R57: actual dyadic-square integral Ribet index

The bounded run `smx61qqk0` proves `ofSquare` in
[`DyadicActualIndex/`](DyadicActualIndex/RESULT.md). On the literal dyadic
Ritter–Weiss `localGlobalSquare`, it constructs
`IntegralRibetIndex base 2 M.matrix M.theta`, rather than merely restating
`ConeArithmetic`.

The actual `LayerGroupRingIndex` class-number comparison,
`kernelMatrixCokernelEquiv` and genuine kernel-base matrix transport are
combined with the supported projection/contraction and tame Hecke tests.
Full dyadic decomposition makes the necessary supported character order
available; this is not character nonvanishing being presented as Fitting
membership.

The hypotheses `hθ`/`hS2`, compatible global/local classes, vertical
surjectivity, bases/matrix identity, ray level, theta readings and Hecke data
remain substantive inputs. **Uncompiled downstream applications are not part
of the acceptance.** There is no new cusp congruence or ordinary Hida family,
and no claimed determinant/Fitting equality, normalized unit, full BS or rank
result. The build's large heartbeat is an elaboration-cost receipt.

The coordinator's independent frozen replay passed in 860.577 seconds,
with 15 standard-only axiom reports overall. See
[verification](DyadicActualIndex/VERIFICATION.md),
`DyadicActualIndex/logs/replay/` and its terminal `M1_...REPLAY_OK` receipt.

## R58: ordinary and signed-minus Frobenius coinduction

The new [`CoefficientTransport/`](CoefficientTransport/) closes the coefficient
part identified after the raw Selmer result. It constructs an explicit linear
equivalence
$$\operatorname{Hom}_R(M,R)\simeq\operatorname{Hom}_O(M,O),$$
with no freeness of $M$, by a Frobenius trace and dual basis rather than a
dimension argument. Precomposition on the actual presentation is natural.

The ordinary group-ring specialization uses coefficient-at-one trace. For the
real `minusGroupRing O G c`, the identity-coset trace, off-coset vanishing and
sign-normalized dual elements are proved directly. The basis vector at the
identity coset is handled separately; every sign is unit without a $1/2$.
The resulting coinduction works over arbitrary commutative $O$, including
$\mathbb Z_2$, and needs only finite/decidable group data, $c^2=1$, $c\ne1$ and
ordinary module/scalar instances.

This does not yet instantiate Lemma 4.21 on actual CM `(B^theta)^-`, `V'` and
`Nabla^-`, identify raw/minus Selmer modules, or compute a Fitting ideal.
Coordinator replay of all four modules took 279.139 seconds, with 15
standard-only axiom reports. Sources, expanded signatures,
[scope](CoefficientTransport/COEFFICIENT_RESULT.md) and
[verification](CoefficientTransport/VERIFICATION.md) are retained.


## R59: relative-norm valuation descent for the classical smoothing unit

The accepted [`NormDescent/`](NormDescent/) proves, for number fields $L/K$
and nonzero $x ∈ L$,
$$v(N_{L/K}x)=\prod_{w\mid v} w(x)^{f_{w/v}},$$
with the exact normalized inertia-degree weights. It uses the genuine
semilocal norm factorization and the equality of the two completion algebra
structures by continuity; no split/unramified hypothesis is inserted.
A corresponding logarithmic formula implements the fibre weights needed by
character sums.

The module applies this to m6's actual full-cyclotomic unit and its relative
norm into every CM intermediate field, proving absolute value one, exact
inertia-weighted finite orders and off-$p$ valuation one. It also proves the
retained $2χ(q)^{-1}(c-χ(c)^{-1})$ prefix is nonzero exactly when $c≠1$,
rather than silently discarding it.

This closes a real finite-place norm/valuation input. It does not prove the
inflated full-character roster, conductor/depletion compatibility, after-norm
$q$-congruence or integral Brumer–Stark absorption. The independent replay
took 428.761 seconds, with 11 standard-only axiom reports. See
[verification](NormDescent/VERIFICATION.md).

## R60: integral raw premise to literal Away(2) and one-real normalization

[`NormalizedInterface/`](NormalizedInterface/) completes the second-stage
literal coefficient bridge. **Given a real integral** `inv θ ∈ Fitt_{Z[G]} Raw`,
it proves R55's normalized premise over `minusGroupRing (Localization.Away 2)`
with the same involution. This is a base change, not $p$-adic descent or an
invented map from `Away 2` into `Z_2`.

The real full-ray-dual projection gives the corresponding tensor-zero class
relation, and R52 produces selected-prime `haw` using exactly the existing
normalized integral lift. A single `OneRealNormalizedDatum` preserves the
accepted empty-finite/all-infinite fields; quotient injectivity identifies its
ε with R47's normalized lift, giving one-real `hfit` on the same module.

The stronger integral raw Fitting member and its odd-primary data are not
produced. The separate finite covariant reverse deletion of Step 5, ordinary
Hida/cusp inputs and the ultimate analytic unit stay open. This is a proved
conditional interface, not an unconditional DKSW or unit theorem.

The full raw, index, normalized and inspect replay took 1018.596 seconds and
checked 21 standard-only axiom reports. See
[verification](NormalizedInterface/VERIFICATION.md).

## R61: general-F pullback and norm-powered depletion

The package [`GeneralFComparison/`](GeneralFComparison/) gives a real
cyclotomic-layer character dictionary. The character is formed from the
actual layer label's first coordinate, and its pullback is restriction of the
rational cyclotomic character to the maximal real subfield, without needing
its original surjectivity. This is a specific residue-projection family, not
all quotient characters.

The corresponding smoothing factors are exactly
$1-χ(q)^{f_w}q^{f_w}$ with the genuine residue degree,
and the literal dyadic depletion set is expanded on the actual finite fibre.
A one-factor product holds only under an explicit all-ramified inertia
hypothesis. The old orbit formula keeps its sign-sheet factor 2 and all its
rational smoothing/Jacobi/depletion constants.

It does not yet give the remaining general-F Artin induction/base-change,
ramified local dictionary, all trivial/even characters or the final unit.
Four rebuilt modules ended with the general-F replay receipt, 16 new and 32
total standard-only axiom reports, and seven expanded signatures. See
[verification](GeneralFComparison/VERIFICATION.md).

## R62: principal-unit congruence after relative norms

[`NormCongruence/`](NormCongruence/) proves, for finite Galois number fields
$L/K$, that if every place `w` over `v` has
$w(u-1)<1$, then
$$v(\operatorname{Norm}_{L/K}u-1)<1.$$
This holds without split or unramified assumptions. The argument uses the
finite product of Galois conjugates, so it never mistakes
$N(u-1)$ for $N(u)-1$.

The valuated-place proof uses the valuation at transformed places rather than
pretending the given place is Galois invariant. A nonempty fibre supplies a
place where the closure of principal-unit products is checked; ramification
indices then correctly transport the inequality downstairs. m6's actual
smoothed unit now has this after-norm congruence along with all three previous
norm-descent clauses.

The remaining work is specifically the weighted character and conductor
dictionary and a genuine integral Stickelberger normalizer. The independent
replay took 316.371 seconds with five standard-only axiom reports. See
[verification](NormCongruence/VERIFICATION.md).
