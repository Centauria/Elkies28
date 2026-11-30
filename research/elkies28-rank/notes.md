# Working notes

## 1. Meaning of the target

Mathematically, after Mordell–Weil finite generation, the target says that the free
rank of the full Mordell–Weil group of the displayed Elkies curve is exactly 28.
`Module.finrank` is zero on an infinite-rank module, so establishing finite generation
is also essential when using point-independence certificates. There is no GRH or BSD
hypothesis in the Lean proposition.

## 2. Existing-work check (2026-11-30)

The Palomar query `https://data.palomar-registry.org/api/v1/results?q=EllipticCurveRank`
returned no entries. The exact target file is absent from
`lefttosolve2/open-math-agents` main. A GitHub issue search found two open PRs whose
titles contain the target ID: PR 103445 is a reduction (not a proof) and PR 103533 is
a proof of its lower-bound step H1. PR 103445's changed-file API records H1 as
`28 ≤ finrank` and H2 as `finrank ≤ 28`; neither is a competing exact-proof PR.
The formal-conjectures issue search did not reveal an exact proof. General web searches
for `rank_elkies28` found the statement but no proof. GitHub's logged-out global code
search was not a reliable exhaustive code check, so this is a best-effort screen.

## 3. Published rank result

Klagsbrun, Sherman and Weigandt, *The Elkies Curve has Rank 28 Subject only to GRH*,
arXiv:1606.07178 (submitted 2016-06-23), gives 28 independent rational points and proves
rank exactly 28 subject to GRH. The abstract also describes the 2-rank of associated
cubic-field class groups as the method for the Mordell–Weil result. This conditional
result does not settle the unconditional Lean target. Source:
`https://arxiv.org/abs/1606.07178`.

## 4. Available lower-bound certificate

Dujella's page `https://web.math.pmf.unizg.hr/~duje/tors/rk28.html` lists the same curve
and 28 points described as independent of infinite order. The merged Left-to-Solve file
`proofs/EllipticCurveRank.WeierstrassCurve.twentyeight_le_rank_elkies28.lean` is 8,155
lines and contains a general finite-generation proof plus a kernel certificate for the
28 points. Its final bridge derives the lower bound from `HasRankGE`. It does not prove
an upper bound. The file was downloaded to `.scratch/sources/` for local inspection;
its full compilation has not yet been run in this session.

## 5. Current decomposition

The lower bound has an existing checked certificate, and the entire exact assertion is
equivalent (given it) to `finrank ℤ elkies28.Point ≤ 28`. Any serious new solution must
supply that unconditional upper bound or refute it by finding more than 28 independent
rational points. A proof assuming GRH, a class-group computation whose correctness is
GRH-dependent, or a bound greater than 28 leaves the target open.

## 6. Exact role of GRH and current literature status

The full text of arXiv:1606.07178, pages 5–10 and 13, gives
`rank E28(Q) ≤ dim Sel₂(E28/Q) ≤ g(E28) + u(E28) + n(E28) = 20 + 2 + 6 = 28`.
The last computation of the right nullspace gives `g(E28) ≤ 20` only if the chosen
factor base generates the relevant class quotient. Generation by primes below the
Bach/Belabas bound is GRH-dependent (Remark 1.1 and Section 4.2 specify GRH for zeta
functions of unramified quadratic extensions). Hence repeating the relation-matrix
computation without that hypothesis does not close H2. The analytic-rank calculation
also uses GRH; using it for the algebraic rank would additionally require the rank
case of BSD.

Dujella's updated history `https://web.math.pmf.unizg.hr/~duje/tors/rankhist.html`,
retrieved 2026-11-30, says that the highest unconditionally known exact rank is 22
(Samuel Li, September 2026); Elkies's 2006 example appears in the lower-bound table at
rank at least 28. This is strong literature evidence that the requested unconditional
upper bound remains a research problem, but is not an independence proof.

## 7. Focused Lean statement audit

`checks/StatementAudit.lean`, compiled by direct Lean 4.33.1 with the installed Mathlib,
copies the exact curve coefficients, discriminant test and target proposition without
using the upstream rank theorem as a proof term. The command
`lean research/elkies28-rank/checks/StatementAudit.lean` exited 0. It confirmed the
nonzero discriminant, `AddCommGroup elkies28.Point`, `Module ℤ elkies28.Point`, and
`Module.finrank R M = Cardinal.toNat (Module.rank R M)`. `#print axioms targetType`
reported only `propext`, `Classical.choice`, and `Quot.sound`; neither the curve nor the
target type has a `sorryAx` dependency. Output is in `checks/StatementAudit.log`.
This is a faithful focused audit, not compilation of the official import and not a
successful submission check. The attempted Lake build failed because Lake tried to
reset a read-only shared Mathlib symlink; no source or deliverable file was changed by
that failure.

## 8. Cross-checks of Ultramath auxiliary findings

Swarm reports are treated as untrusted until checked locally. The generic bridge copied to
`checks/GroupRankBridge.lean` was compiled directly on 2026-11-30; its discriminant,
rationalization, additive-equivalence and no-small-2-torsion lemmas all report only
`propext`, `Classical.choice` and `Quot.sound`. In particular,
`finrank ℤ A = finrank ℚ (ℚ ⊗[ℤ] A)` holds without a finiteness hypothesis, and an
additive equivalence with `Fin 28 → ℤ` forces finrank 28. This is useful API, not a rank
proof.

`checks/finite_field_counts.py` independently implements both the original Weierstrass
equation and its completed-square form over every residue. It gives counts 33, 40, 40,
49, 52, 56, 60 at p = 23, 29, 31, 37, 41, 43, 47, and asserts that each prime has good
reduction using the exact discriminant product. A contradictory list in another member's
report is therefore not used. The good-prime torsion injection divides the torsion order
into gcd(33,40) = 1, so E(Q)_tors is trivial. This confirms the torsion aspect, but does
not improve either rank bound. Some numerical height-pairing reports are not being used
as rigorous certificates: they do not provide interval error bounds, and the existing
kernel-checked lower-bound certificate is stronger evidence anyway.
