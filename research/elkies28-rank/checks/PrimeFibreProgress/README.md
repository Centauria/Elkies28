# Actual K28 prime-fibre progress

The source in `formal/ExponentDiscriminant.lean`, `K28RepeatedRoots.lean`,
`K28RepeatedLiteral.lean`, `K28PrimeFive.lean`, `PrimeFiveLiteral.lean`,
`K28PrimeSeven.lean`, and `PrimeSevenLiteral.lean` is byte-identical to the
reviewed donor versions. SHA-256 hashes are in `SHA256SUMS`.

Coordinator rebuild logs are `../RepeatedRoots-coordinator.log` and
`../SmallPrimes-coordinator.log`. Every build exited 0, in the dependency order
shown there, using the imported `.scratch/descent-export` oleans. Source was
read separately, not judged solely from submitted receipts. All principal
axiom lists are only `propext`, `Classical.choice`, and `Quot.sound`.

The large-prime proof first shows that the conductor exponent divides the
polynomial-order index and the power-basis discriminant is the field
 discriminant times the square of that index. It then checks exact repeated
factorizations and distinct normalized factors. Small-prime proofs exhibit
integral generators, use a mod-23 irreducibility certificate to prove that
they generate the cubic field, and prove the relevant exponent condition from
an explicit derivative multiplication matrix. Exhaustive modular factors then
count the actual K28 primes over 5 and 7. The literal normalized-factor
under-fibres are supplied by the already checked common transport.

Completed actual fibres: 3 and 5 have 3, and 7, 48463, 20650099, P1 and P2
have 2. The remaining five primes are 2, 11, 13, 17, and 19. No total 26-place
count, localized class-group bound, or rank upper bound is claimed here.
The p=7 source retains a non-fatal `haveI` linter warning; it has no failed
elaboration or sorry-generated axiom.

## Completed twelve-fibre count

`ConductorDiscr.lean`, `IntermediateDelta.lean`, `IntermediateSquare.lean`,
`IntermediatePolynomial.lean`, and `IntermediateFibres.lean` now certify the
actual K28 fibres at 17 and 19. The coordinator repaired the donor's final
finite polynomial-factor elaboration, without modifying its integral generator,
derivative norm, or discriminant/exponent argument. All sources were rebuilt in
order (`IntermediateRebuild.log`), and all inserted `#print axioms` lines agree
with the standard set.

`K28PrimeTwo.lean` proves the dyadic exception without p-maximality. The two
candidate residue roots give distinct dyadic ideals containing theta and
theta+1, hence at least two dyadic prime ideals. On the other hand, delta
belongs to all dyadic primes, so any three would have a product dividing the
principal delta ideal. Because every dyadic ideal has even absolute norm, their
product gives an 8-divisibility of Norm(delta). Explicit norm computation gives
v_2(Norm(delta))=2, contradiction. The actual dyadic cardinal is therefore
exactly 2. Fresh coordinator build: 6.72s; all principal axiom lists standard
(`K28PrimeTwo.log`).

After substituting all twelve ordinary certificates plus the known p=3 value,
`BadPrimeFibreProgress.ncard_primesAbove_eq_26` is a theorem, not a
conditional GP count. Its five axiom reports, and those of the two subsequent
numerical consequences, are standard. In particular,
`dimE28UnitSquare_eq_29` and `12 <= classTorsionRank2 (T.integer ...)` now
follow without class-group or GRH inputs. `dimNormSel <= 16+g_S` is established.
The final `rank_elkies28_eq_28_of_localized_class` still has the genuine
localized `g_S <= 12` hypothesis; no rank upper bound or OMA solution follows
from the place count alone. `GlobalNormWitness.lean` was also rebuilt cleanly,
but supplies only a generic candidate valuation functional, not its global
Kummer-killing property.

## Qualified partial Kummer input at 20650099

The latest `BigPrimeKummer.lean` from the active functional direction was
independently rebuilt (4.27s). Eleven further declarations were then printed
from its imported olean; all eleven have only the standard three axioms.
It gives explicit repeated/simple Kummer-Dedekind ideals, their (e,f) values,
and h'(beta) in w but not w^2 and outside u. These are local ideal/valuation
inputs only. There is no valuation-to-normalized-curve transport or global
point-killing functional here yet, and the separate abandoned p-maximality
draft with sorryAx was not imported.
