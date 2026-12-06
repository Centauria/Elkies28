# Coordinator verification: K28OrdinaryClassTransport

Origin: accepted `smxb9nm13/m3`, direction d8. Member source, source/dependency
manifests and `Receipt.sha256` passed. Independently copied Lean source SHA-256
is `03f2181629a20a367f26c0c41a244af69a1afe31f22743fe4d619c55f5fae30f`.
The installed source differs only by removal of one surplus blank line at EOF; declarations and proofs are unchanged and the authoritative member hash above remains recorded.

Independent recompilation at `.scratch/elkies28-smxb9nm13-m3-review/` exited
0 and confirmed all 19 reports use only `propext`, `Classical.choice` and
`Quot.sound`. No `External.*`, `sorry`, `admit`, `native_decide`, `opaque`,
`unsafe`, custom axiom or `implemented_by` is retained.

The mathematical review checked the actual prime-class compatibility and
commutation of `ordinaryPi` with the accepted ring class equivalence. Equal
integral kernels follow from this isomorphism. `twoSpan` generation and the
integral row-span-exactness proposition are transported as equivalences only;
neither is assumed or discharged. The full prime family, every raw-row
producer, generation, rank equality, saturation/class number and exact
integral kernel remain **NOT YET**.

`replay.sh` checks `SOURCE.sha256` and `DEPENDENCIES.sha256`, freshly elaborates
this one new module and regenerates `Receipt.sha256` after complete success.
