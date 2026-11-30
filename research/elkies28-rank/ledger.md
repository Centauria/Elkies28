1. OPEN [goal]: Prove or refute the exact unconditional Lean equality finrank Z elkies28.Point = 28 without sorry, extra axioms or native_decide — problem.md
2. OPEN: Establish the unconditional upper bound finrank Z elkies28.Point <= 28, or produce a rigorous counterexample — notes.md#5
3. TRIED #2: Reusing Klagsbrun-Sherman-Weigandt class-group or analytic-rank computations cannot close H2 without GRH; the class-group generating bound is explicitly GRH-dependent, and analytic-to-algebraic rank would also require BSD
4. TRIED #1: No Lean semantic shortcut emerged: the focused audited curve and target type have only standard axioms, correct group and module instances, and ordinary Module.finrank semantics
- checkpoint after #4: stalled 1
5. PROVED: Generic finrank rationalization and additive-equivalence bridge, exact discriminant and no root of the completed 2-division cubic modulo 23 are kernel-checked — checks/GroupRankBridge.lean
6. CHECK #5 [lean]: PASS direct Lean 4.33.1 compilation exited 0, with only expected foundational axioms for each checked theorem — checks/GroupRankBridge.log
7. PROVED: The Elkies curve has trivial rational torsion: good-prime reductions of orders 33 and 40 at 23 and 29 force the torsion order to divide their gcd, which is 1 — notes.md#8
8. CHECK #7 [compute]: PASS two residue-by-residue implementations independently computed #E(F_23)=33 and #E(F_29)=40; exact discriminant checks establish good reduction — checks/finite_field_counts.log
- checkpoint after #8: progress
9. PROVED: The full self-contained Lean certificate, locally shimmed without axioms and with only the intended differences from the merged upstream lower-bound proof, establishes 28 <= finrank Z elkies28.Point — checks/LowerBoundLocal.lean
10. CHECK #9 [lean]: PASS the exact persistent source bytes were compared with the successfully compiled audit copy; all three axiom checks returned only propext, Classical.choice and Quot.sound — checks/LowerBoundLocal.log
11. PROVED: The 28 published points are Z-linearly independent because their reduction images in the product of E(F_p)/2E(F_p) form a full-rank matrix over F_2 — checks/F2Independence.sage
12. CHECK #11 [model]: PASS independently repeated Sage enumeration obtained a rank-28 matrix over 23 good primes, and the resulting certificate matched byte for byte; the minimal-relation argument was reviewed — checks/F2Independence.txt
13. TRIED #1: Independent status assessments and computation confirmed rigorous lower bounds but no unconditional upper bound: stopped at the exact class-group/2-Selmer gap rather than repeat GRH-dependent routes or unbounded numerical scans
