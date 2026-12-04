**Status: continued exploration — no proof or refutation of the exact target.**

This addendum records the second, independent Ultramath run `smx2y90cx` and the
initial follow-up p-adic computation. It supplements the earlier `NOT YET` report.
The exact unresolved obligation remains an unconditional upper bound
`Module.finrank ℤ elkies28.Point ≤ 28`.

## Accepted contributions

Five contributions were reviewed and independently checked:

1. **K3 specialization and finite cosets** (m8, direction d4). The equations in
   arXiv:2608.25406 were independently checked. The rank-28 fiber is exactly
   `t0=-9529/5471`, with `deg(4S^3-T^2)=24`, `gcd(...,..., derivative)=1` and
   `det(G)=948`. There are 1311 norm-4 classes, 26672 mod-2 classes of norm 6,
   65792 admissible classes and 39120 remaining quadratic-section classes. The full
   39120-line coset certificate was reproduced byte for byte (SHA-256
   `82d55ae2e458ac204dd663da1d570b89c5de565fa332331ca1bba87543b1fb51`). A journal
   caveat: the raw norm-6 file includes both signs (53344 rows, exactly two per
   mod-2 class); a summary count mislabeled that row count but does not affect the
   coset result. The report rigorously shows why finite hole searches and saturation
   checks alone cannot give a rank upper bound.
2. **Parity and higher descent** (m7, d6). With `v=dim Sel_2`,
   `w=dim im(Sel_4→Sel_2)` and `c=v-w`, Brumer–Kramer, root parity +1 and the
   alternating Cassels–Tate pairing give `r ≤ 2 floor((g+8)/2)-c`. No g or pairing
   certificate is established. Conditional milestones are: `g≤21` requires no
   pairing; `g≤23` with `c≥2` requires one nonzero actual pairing; `g≤25` with
   `c≥4`. The general sufficient condition is
   `c≥2 floor((g-20)/2)`. The arithmetic Lean file compiled with only
   `propext` and `Quot.sound`; no axioms beyond the standard three were used in it
   for existing infrastructure checks. All local root numbers were independently
   multiplied over the complete bad-prime support and gave +1.
3. **Odd prime/module data and isogenies** (m1, d8). Sage computations exclude every
   possible rational prime-degree isogeny (positive controls included), prove
   `psi_3`, `psi_5` and `psi_7` irreducible, and identify `Gal(psi_3)=S4`. Full
   `GL_2(F_3)` follows from the determinant character, forcing a totally complex
   degree-48 3-division field. The central `-I` kills group cohomology and yields an
   explicit finite S-unit reduction `rank ≤ dim Sel_3 ≤ (24+s+g)/2`. This does not
   bound that invariant space from above: rank≥28 forces `n=24+s+g≥56` and `g≥32-s`.
4. **Artin-L and Hecke-sum reduction** (m5, d2). For the non-Galois cubic K28,
   `ζ_K/ζ = L(s,ρ)` with the standard dihedral Artin representation `ρ` of `S_3`.
   Its closure is unramified cyclic cubic over `Q(sqrt D)`, so relevant class
   characters are not Dirichlet characters, and the cited Burgess bounds do not
   apply directly. The class-unit identity is `(hR)/(h0 R_U)=J/i`. A sufficient
   analytic milestone is `h<4*2^20 = 2^22 = 4194304` combined with the parity
   bound. Its analytic hypotheses—an Artin L-value bound and unit saturation—are
   not established. Exact ECPP certificates were revalidated. Independently:
   `A_K(200439)=1569243`, all 200438 direct factor products matched, and all 18021
   maximal-order residue-degree comparisons passed. The coefficient file matches
   SHA-256 `3b8adc2d77bfcfc541e408ffeaaf7f389cb60046811073b6ceea777371027691`.
5. **Exact half-saturation of the K3 sections** (m4, d7). Let `L` be the lattice of
   Elkies's 17 sections specialized to t0. Then `L ∩ 2E(Q) = 2L`, preventing an
   exact-halving route to a 29th point. Every relation to the published 28 points was
   checked by exact elliptic-curve addition; the relation matrix has Smith diagonal
   all ones. The exhaustive `2^17` classes collapse to zero over nine primes;
   independently, a 17×18 F_2 matrix has rank 17, with an independent GP rank check.
   Points with `2R` outside L, near-hole quartics, odd saturations and all Selmer
   bounds remain uncovered.

## p-adic finite-calculation lead

Kato's Theorem 18.4 gives, in the non-Tate case,
`rank E(Q) ≤ ord_{s=1} L_{p,a}(E)`. At good ordinary p=29, `a_29=-10` and the unit
root is `19 mod 29`. Thus a certificate `[T^28]L_29 != 0` would force `ord ≤ 28` and,
because rank ≥28, equality. The proposed Amice/mod-omega_1 computation reduces this
to 56 unitary modular symbols:

`C28 ≡ 15 * Σ_a (9*[u_a/841]^+ - 2*[a/29]^+) mod 29`,

with `(u_1,...,u_28)=(813,2,380,120,759,93,442,472,9,126,301,534,274,449,392,
567,307,540,715,832,369,399,748,82,721,461,839,28)`. The unit list and α were
independently recomputed, and the member's normalization test agrees with Sage on
389a1. Exact computation `isogenies_prime_degree_genus_plus_0(E,29)` returned `[]`.

This is only a candidate formula, not a completed certificate. No elkies28 modular
symbol values have been produced or checked. In particular, even a future correct
nonzero value would distinguish a mathematical rank proof from the separate problem
of supplying the heavy Kato formalization required by the Lean target.

## Follow-up computation attempts and their limits

The direct background script is `.scratch/elkies_modular_coeff.sage` (ten-minute
limit). Its log prints `unit list verified` but stops during
`E.modular_symbol(sign=1, implementation='eclib')` construction. Default eclib
normalization requests `100*isqrt(conductor)` coefficients; this curve's conductor
has 142 digits, so that default route is not a reasonable local initialization.

A separate `implementation='num'` experiment was therefore tried with the same
coefficients. Even the single modular-symbol construction at `1/29` produced no
value within 120 seconds and was stopped. No numerical value, symbolic certificate,
or error interval exists from either experiment. **The empty logs do not show that
C28 is zero.** No further blind retry has been scheduled.

The next justified implementation change would be a modular-symbol algorithm with
an independently proved normalization/cost model that avoids both the default
`100*isqrt(N)` initialization and the constructor bottleneck of the current `num`
backend. A generic rank call or a low-precision numerical hint would not replace
that requirement.

## Other findings that did not produce a completed target solution

The relation-matrix and alternative class-group certification directions (m2, m3
of the earlier m1/m2 enumeration convention, and m6) did not end with complete
Lean/math proofs. PARI admits no free shortcut: source inspection shows that
`bnfcertify(b,1)` still performs `bnftestprimes` up to `zimmertbound` of size about
`sqrt(D)`, here about `1.4×10^68`. Offline `lfun` initialization on the exact cubic
field overflowed. Analytic class-number proposals still need complete unit regulator
and saturation data.

For the totally real cubic, a correct class-number sufficient bound is `h<2^22`:
this implies `g≤21`, after which root parity gives rank 28. An earlier erroneous
claim equating `v_2(h)` directly with the dimension g is explicitly rejected.
No class number `h` or rigorous unit index was obtained.

## Provenance and checking restrictions

Member reports and files are untrusted input until independently checked. No
`OMA.solution` or `OMA.disproof` has been submitted. Numerical height pairings
without interval error bounds remain supplemental only. Software timeouts and
backend failures were not treated as mathematical impossibility proofs. Sources
include KSW arXiv:1606.07178, Elkies arXiv:2608.25406, Shukla–Stoll arXiv:2302.01640,
Dokchitser–Dokchitser Theorem 1.4, Kato 2004 Theorem 18.4, and Elkies's Burgess
paper DOI 10.1007/s40993-024-00601-x (zbMATH Zbl 1590.11072).

## Formal draft collection: third follow-up run

The scoped draft run `smx33yab0` completed with four accepted reports and additional
salvaged compiling artifacts from ended members. It does not change the open target
status. Its reusable content is a rigorous formal reduction layer: no rational
2-primary torsion, an exact `F₂` half-saturation kernel and abstract saturation API,
finite class-count/duality lemmas, correct alternating-radical parity criteria,
Gram/regulator index scaling, and the mod-2 rank-bound interface.

The seven persistent files are indexed with every remaining hypothesis in
`formal/README.md`. Coordinator verification is reproducible through
`checks/verify_draft_collection.py`: all seven source files compile, all 245 explicit
named theorems/lemmas have standard foundational axioms only, and exact cross-file
applications elaborate against the pinned curve. Matrix data and the right inverse
were independently recomputed. The failed height-pairing experiment was excluded.
No result here discharges `Bounds.upper`, the original unconditional upper bound.
