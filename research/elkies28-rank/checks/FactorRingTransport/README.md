# Actual factor-ring / ordinary-class transport

**Status: independently rebuilt and accepted scoped component.  This proves an
ordinary factor integral closure equivalence and a conditional ordinary rank≤20.
It does not prove localized S-integer rank≤12, generation, hU/hcard, GRH or
OMA.solution.**

## What is genuinely identified

`formal/FactorRingTransport.lean` constructs:

* `factorIntegersEquiv : ringOfIntegersFactor ≃ₐ[𝓞ℚ] 𝓞 FactorField`, using
  `IsIntegralClosure.equiv` and the real scalar towers; no alias is asserted.
* `factorIntegersRingEquiv_K28 : FactorIntegers ≃+* 𝓞 K28Cubic.K`, its composite
  with `NumberField.RingOfIntegers.mapRingEquiv cubicX_algEquiv_K`.
* the ambient-field computation formula and the identity of the first stage on
  ambient elements.
* induced `ClassGroup` and `HeightOneSpectrum` equivalences.
* `factorClassGroupEquiv_K28` and an invariance proof of 2-torsion finrank
  across class groups of Dedekind rings.  It transports two-torsion as an
  additive group and uses cardinalities, rather than confusing an arbitrary
  linear equivalence with an ideal-class isomorphism.

The existing `SelmerUnitClass.classTorsionRank2` and `ClassCount.twoRank` are
then shown to be definitionally matching rank expressions, so the old ordinary
K28 payload transports to `FactorIntegers`.

## Conditional numerical consequence and explicit boundary

`factor_classTorsionRank2_le_twenty_of_payload` takes the **same complete old**
parameters:

* `f : Fin 92638 → Additive (ClassGroup (𝓞 K28Cubic.K))`;
* `hgen` for ordinary class-generation modulo squares;
* `A : Matrix (Fin 149155) (Fin 92638) ℤ`;
* `hA`, the principal-integral relations;
* `hk : 92618 ≤ rank(A mod 2)`.

After rewriting by the ring-equivalence rank invariance, the existing K28
conditional class bound gives rank≤20 for the actual nonlocalized factor ring.
No hgen/hA/hk is proved here, and no matrix/new certificate is claimed.

This is **not** the extendedHom/localization rank `g_S≤12`.  It supplies no
`T.integer` naturality, prime-above subset transport, S-unit dimension, base
bad-prime cardinality, GRH/generation fact, or final rank theorem.

## Verification

Primary build 3.41 s, independent importing consumer 2.23 s.  All ten primary
and nine consumer axiom reports contain only
`propext/Classical.choice/Quot.sound`.  Hash records for final source, olean,
logs and dependency objects pass.  The retained `AUDIT.txt` also notes rejected
older attempt logs are not accepted evidence.  Files, receipts and this scope
are kept in the present directory and in `formal/FactorRingTransport.lean`.
