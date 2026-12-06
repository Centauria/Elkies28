# BDF tent-transform zero-side obstruction

This is a fresh exact analytic result, not a class-group or rank completion.
`bdfTentPhi` is the literal BDF tent integral. The source proves its closed form
`2*(cosh(Lz)-1)/(L*z^2)` through an explicit primitive, and hence gives the
nonnegative critical-line weight `2*(1-cos(Lt))/(L*t^2)` for nonzero `t`.

It also proves a negative real BDF tent transform at
`s = 5/6 + Iπ/log(200440)`, which is strictly in the previously supplied
`[1/32,31/32]` zero-localization region and off the critical line. This specific
point is **not** asserted to be an L-function zero. The result does not refute
BDF, ordinary prime-class generation, or Elkies28. It strictly rules out using
the zero-region alone to infer pointwise nonnegative real zero weights, for
example by an unsupported maximum-principle shortcut.

All seven raw axiom reports use only `propext`, `Classical.choice`, `Quot.sound`,
with no `External`, ERA/ERH, or new hypotheses. Fresh module compilation uses
pinned Lean 4.36.0, `-j1` and external fd-9 `flock`. `replay.sh` chooses a
fresh out path unless a new positional directory is supplied.
