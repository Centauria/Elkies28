# Actual quadratic CFT, analytic continuation, and BDF selector

**Bounded arithmetic–analytic components; not `Re>1/2` hH, full BDF generation, GRH, hg, or rank=28.**

The package includes actual class-field and source code, not just an interface wrapper:
a backward ideal-class-character to quadratic fixed field/ray-character dictionary,
finite and infinite nonramification, degree-two and total-reality, modulus-one prime
values and the pure quadratic Artin factorization. Its main analytic continuation
uses predefined `P`/`entireRayHeckeL` exactly; no replacement normalization is
silently substituted.

The newly rebuilt `AnalyticInterface.lean` has source SHA-256
`9ab8bd49698b3a7be920a676ddf46934048f8e9fd21de903287d8cc78b57fc77`, not an opaque
cached olean substituted for the domain theory. `QuadraticLandauBridge.lean` extends
the Dedekind product via holomorphicity on all of `ℂ`. The K28 continuation uses the
unique quotient character, identified by pulling back to the original class character,
and hence really produces the identity for the constructed object.

The codes `k28_200440_twoSpan_or_zeroFreeRayClassObstructor` and its predecessor
implement conditional dichotomies: generation **or** a genuine quadratic ray
obstructor. They do not assert class generation. In the obstruction branch, both the
original character and its completely real quadratic extension are constructed,
with Frobenius/prime semantics preserved and nonzero L-functions only on
`Re s>31/32`. The full problem `Re>1/2` remains intentionally open.

`CompatibilityLayer.lean` adds the actual CM/totally-real gamma correction and a ℚ-at-
2 counterexample: the previous CM completion cannot just be renamed for totality of
a real field. No external axiom or existing `LiteratureERH` dependency is admitted.

`replay.sh` builds all 12 project modules, including a genuine fresh
`AnalyticInterface`. Accepted dependencies are the BDF localization replay and fixed
67 core; the raw matrix replay and original Windows `.olean` are not called as
trusted proofs. Every module checks raw axiom reports against the standard allowed
set (normalized for Lean's `.{u}` universe suffixes).
