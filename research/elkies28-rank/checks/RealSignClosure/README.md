# Actual real-sign Kummer kill

## Proved Lean result

`formal/RealKummerKill.lean` provides real sign characters, ordered-root
factorizations and the actual normalized derivative as a member of `NormSel`.
`formal/RealSignClosure.lean` specializes them to the normalized Elkies cubic.

For ordered real roots `r1 < r2 < r3`, an affine point has
`(x-r2)(x-r3)>0`, because the other case forces the right-hand cubic to be
negative although it equals `y^2`. Rational roots are excluded by the proved
irreducibility/no-rational-two-torsion certificate. Infinity is handled by
`normMu.map_zero`. Thus the product of the signs at `r2,r3` vanishes on every
`normMu P`.

The normalized derivative `f'(theta)/N(f'(theta))` has opposite signs at the
middle and largest roots: `N(f'(theta))=-disc f<0`, while `f'` is negative at
the middle root and positive at the largest. Hence its square class is an
explicit nonzero witness. This is not a functional restricted to the 28 known
points, nor one defined by its vanishing on the Kummer image.

The exported declarations are:

- `pairSignFunctional_ne_zero`;
- `pairSignFunctional_normMu` for every normalized point;
- `exists_pairSignFunctional_killing_normMu`;
- `twenty_nine_le_dimNormSel`;
- `thirteen_le_localized_class` and `localized_class_not_le_twelve`;
- `rank_elkies28_le_28_of_localized_class13` and its equality form.

All declarations above, as well as `e28_three_real_roots` and
`derivativeNormClass`, depend only on `propext`, `Classical.choice`, and
`Quot.sound`. No `sorry`, new axiom, `opaque`, or `native_decide` occurs in the
two source modules.

## New arithmetic consequence

The proved lower bound makes the Kummer image 28-dimensional (after the exact
Kummer kernel/normalization argument). A nonzero character killing it excludes
`dimNormSel = 28`, so `29 <= dimNormSel`. Together with the already proved
`dimNormSel <= 16 + g_S`, this yields `13 <= g_S` for the genuine localized
`T.integer`, not an ordinary class group.

Consequently the earlier alternative `g_S <= 12` is **false**. The exact rank
equality now follows in Lean from the single residual numerical hypothesis
`g_S <= 13`; with the new lower bound this is equivalently `g_S = 13`. Neither
that upper bound nor the original equality is asserted unconditionally here.
`OMA.solution` used in the equality adapter is the previously checked lower
bound `28 <= finrank`, not a declaration of the full target.

## Independent replay

Using the existing checked cache `.scratch/descent-export`, the coordinator
serially rebuilt the two modules with `lean -o` and then compiled
`Consumer.lean`, which imports the cached `RealSignClosure` and prints the exact
signatures and axiom lists. All three exited 0:

| check | seconds | maximum RSS KiB |
|---|---:|---:|
| `RealKummerKill.lean` | 3.50 | 6,872,920 |
| `RealSignClosure.lean` | 3.74 | 6,884,840 |
| `Consumer.lean` | 2.32 | 6,804,368 |

See `RealKummerKill.log`, `RealSignClosure.log`, `Consumer.log` and the `.time`
receipts. The first two only have unused-simp-argument warnings. No large Lean
build ran concurrently with another Lean build.

## Scope not discharged

This does not prove GRH, small-factor-base generation, `g_S <= 13`, or the
final Mordell--Weil equality. It also does not import the separately computed
class characters. It finishes the entire all-point functional premise and
leaves precisely the sharp localized class-rank equality to establish.
