# Universal and raw principal relation producers

For every nonzero unit of the fraction field of a Dedekind domain, this package
constructs the complete finitely supported principal-exponent vector from the
actual `FractionalIdeal` factorization and proves that it lies in the ordinary
class-group free-map kernel. Negative exponents are retained. Explicit prime
power factorizations determine the same vector, and a finite family version is
proved equal to the requested sum-of-coordinate-projections `classGroupMk` map.

For genuine K28, `c1 * (a+b*alpha)` is exactly the accepted integral
`scaledRaw a b`, and its raw principal fractional ideal is the coercion of
its genuine integral principal ideal. Any literal row whose supplied valuation
vector or full ideal factorization matches the raw principal exponents is hence
in `ker finitePi`. The nonzero-pair proof uses linear independence of 1 and theta.

This is a genuine global semantic producer, not the desired complete numeric
instantiation. It does **not** construct the whole retained `Fin 92638` family,
prove the 149155 numerical CSR/count equalities, prove ordinary generation or
integral kernel exactness, or touch the remotely owned `dim W=2` task.

Both modules fresh independently replayed under Lean 4.36.0 with the exact
14-entry path, `-j1` and external `flock 9`; all 16 principal `#print axioms`
reports use only the permitted three standard axioms. `SOURCE.sha256` and the
80-file `DEPENDENCIES.sha256` were checked. Adopted caches are dependencies,
not newly rebuilt upstream proofs. Use a fresh `REPLAY_OUT` with `bash replay.sh`.
