# Ordinary K28 scalar relations

The accepted declaration is
`Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows`:

```lean
∀ (i : Fin 149155), 133640 ≤ i.val → ordinaryPi (FullData.A.row i) = 0
```

That is all **15,515** scalar `b=0` CSR relations on the real maximal-order
ordinary family. The 16 interval modules, 157 source shards, and independently
constructed six exceptional rows are included. The aggregate has 155 binary
threshold tests. Special rows 133640–133644 and 134447 are covered; 134447 also
has a separate split-block proof and must not be double-counted.

`VERIFICATION.md` contains actual coordinator replay receipts and carefully
separates 15 adopted group artifacts from the freshly rebuilt repaired group,
its omitted-six shard, aggregate and representative shards. All resulting axiom
reports are subsets of `propext`, `Classical.choice`, `Quot.sound`.

This closes the scalar portion of the raw ordinary presentation relation family.
There is no proof here of the other **133,640** non-scalar rows, integral
ordinary generation, true class number, saturation, exact kernel, or final rank.
The package does not consume ambient upstream `rank_elkies28` or its `sorryAx`.
