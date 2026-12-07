# K28: complete local-square certificates above 7

These are source recompilations after the power interruption, not reused olean
results.  The six modules were compiled in dependency order with Lean 4.36:

```text
P7SolArithmetic
P7SolLocal
P7SolNumeric
P7SolResidue
P7SolSquares
P7SolFibre
```

The final declarations are

```lean
Elkies28.K28KummerCertificates.chi110_squareOfSeven :
  Elkies28.K28KummerCertificates.squareOnFibre
    Elkies28.K28KummerWitnessData.chi110_integral 7
Elkies28.K28KummerCertificates.chi101_squareOfSeven :
  Elkies28.K28KummerCertificates.squareOnFibre
    Elkies28.K28KummerWitnessData.chi101_integral 7
```

They quantify over every genuine height-one prime of the ring of integers of
K28 lying over 7.  The two-prime exhaustion and both original Kummer witnesses
are used; no abstract replacement class group is involved.

`P7SolFibre.log` records both declarations and exactly the axiom set
`[propext, Classical.choice, Quot.sound]`.  These certificates establish only
the fibre over 7, not the remaining small fibres or the final `dim W = 2`
theorem.
