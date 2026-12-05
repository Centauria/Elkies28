# Actual K28 raw factor-base columns 25--64

## Accepted bounded result

`Elkies28.K28RawSegment25To64.rawSegment : Fin 40 → HeightOneSpectrum (𝓞 K28Cubic.K)`
realizes the forty zero-based raw columns 25 through 64 in the *full maximal
order*. The family retains raw-file order, not a positional GP/root sort.
For every index the code proves:

- membership in the prime fibre over the explicit rational `residuePrime`;
- the exact prime-ideal span using the translated monic-cubic root;
- `absNorm = residuePrime` and `inertiaDeg = 1`;
- the raw-to-translated root substitution, and vanishing of both literal
  polynomial evaluations, so no root-label convention is assumed.

The per-prime modules construct the complete fibres over 26 rational primes.
Nineteen of these have a retained linear prime and an explicit quadratic
complement; seven split completely (`107, 131, 137, 211, 251, 269, 271`).
They prove the relevant absolute norms, ramification/inertia degrees,
exhaustiveness of the fibres and the resulting ordinary class relations.
The unified segment also exports the complement relations and the seven scalar
relations `raw_row_133647_segment` through `raw_row_133653_segment` in the
literal retained raw-column order.

## What this is not

Only 40 of the 92,638 retained coordinates are constructed. Neither a complete
`Fin 92638` family nor the global zero-column-deletion map is supplied here.
There is no class-generation proof, no complete ordinary relation presentation,
no reverse kernel inclusion, no `g_S0=15`, no `g_S≤13` and no rank theorem.
This producer does not address BDF analytic input or the remotely owned
`dim W=2` problem.

`source-data-audit.txt` records an independent comparison of all 40 column
labels and the seven split row locations against the original files in
`checks/FullMatrix/data`. That comparison is provenance and data validation,
not a substitute for the actual Kummer–Dedekind/class proofs in the Lean files.

## Verification and provenance

The member direction `smxaszk7i/m3` ended abandoned **without a submitted
solution report**. This package is therefore a coordinator's independent
bounded assessment of the left-behind source, not a member verdict and not a
claim that the direction itself was completed or accepted through the
Ultramath tool.

All 28 modules in the unified source's dependency closure were copied into
`.scratch/elkies28-smxaszk7i-m3-review/` and freshly compiled under pinned
Lean 4.36.0 and its 14-entry `LEAN_PATH`. They produced 229 raw `#print axioms`
reports, all within `{propext, Classical.choice, Quot.sound}`. The common
helper lacked an independent member success receipt and is explicitly freshly
rebuilt, rather than inferred from an old olean. Only the accepted fixed-67
`K28PrimeThree` core is adopted; no 1351-module or fixed-67 replay was rerun.

Run `bash replay.sh`. It verifies `SOURCE.sha256`, checks prohibited
constructors, compiles all 28 modules serially with private output and
`flock 9`/`-j1`, then rechecks the expected report count per module. Use a
fresh `REPLAY_OUT` if the previous output status already exists.
