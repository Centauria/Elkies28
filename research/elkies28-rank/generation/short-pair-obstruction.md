# Short-pair obstruction: exact group and character criteria

## Verdict

The 22 short inputs give **ordinary ideal classes in `C[2]`**, with a proved lower bound `dim C[2] >= 20`; they do not give 22 elements of `C/2C`, 22 global class characters, or retained-prime representatives. No combinatorial or residue-character consequence of the present data proves ordinary mod-two generation.

There are useful **conditional** reductions, but each has a genuine extra hypothesis:

* Twenty verified pair classes whose **images in `C/2C`** are independent, plus all certified row relations, prove `dim range(ordinaryPiModTwo) = 20`. Surjectivity still needs an independent ambient bound `dim(C/2C) <= 20`, or another whole-group coverage theorem.
* A connected pair graph propagates membership in the retained range from **one direct/basepoint membership per component**. Pair membership alone cannot recover individual membership. An odd cycle gives no additional constraint over `F2`.
* If the short classes exhaust `C[2]`, their quotient images lie in the retained range, and the 2-primary part of `C` is elementary, then retained mod-two generation follows. This is a whole-torsion coverage theorem, not a consequence of the rank lower bound.

The `0/22` direct and `0/231` pair GP searches supply none of these positive hypotheses. They are bounded failures to clear particular reduced representatives, not nonmembership proofs.

## 1. What the imported 22-family actually is

Write `C` additively for the ordinary ideal class group and put `J_i = shortIdeal i`, `z_i = shortUnit i`. The integral identities are

```text
u_i^2 = z_i v_i,       a_i z_i + b_i v_i = 1,
```

which certify `(z_i,u_i)^2 = (z_i)`; see [K28ActualTwoTorsionShort.lean:2054-2081](../../../proof/K28ActualTwoTorsionShort.lean#L2054-L2081) and the generic ideal calculation in [K28SquareIdealPair.lean:19-58](../../../proof/K28SquareIdealPair.lean#L19-L58). Thus

```text
s_i := [J_i] in C,        2 s_i = 0,        s_i in C[2].
```

It is the **square** `J_i^2` that is principal. Nothing here says that `J_i` itself is principal or is a retained prime. Nor is `s_i` a square root of some independently given torsion class: it is a chosen ideal root of the principal class `0`.

The map called `binaryClassHom` is

```text
beta : F2^22 -> C[2],       beta(c) = sum_i c_i s_i.
```

This is exactly its codomain and formula in [K28ClassTwoTorsionBridge.lean:206-241](../../../proof/K28ClassTwoTorsionBridge.lean#L206-L241). Its kernel is measured by

```text
beta(c) = 0  <->  unitTimesFieldSquare(binaryElement shortUnit c),
```

not by a character matrix; see [K28ClassTwoTorsionBridge.lean:243-263](../../../proof/K28ClassTwoTorsionBridge.lean#L243-L263). In particular, `beta` measures ordinary class relations among the `s_i`; it does **not** measure generation of `C`, membership in `C/2C`, or evaluations of a dual class character.

The `charMatrix` has a different purpose. Its entries are quadratic-residue values of the integral `z_i` at 22 explicit residue data. A left inverse makes every nonzero binary product have a detecting residue row, proving that neither that product nor its negative is a field square; see [K28ShortCharacterRank.lean:40-94](../../../proof/K28ShortCharacterRank.lean#L40-L94) and [K28ActualTwoTorsionShort.lean:2083-2123](../../../proof/K28ActualTwoTorsionShort.lean#L2083-L2123). These are **field/integer square-class detectors**, not characters of `C` or `C/2C`.

For `c in ker beta`, the class relation gives `z_c = u y^2` with `u` an algebraic unit. The actual Dirichlet cover leaves a sign and two free unit coordinates. The sign is absorbed into the two nonsquare alternatives, and the remaining tag injects `ker beta` into `F2^2`; see [K28ShortSquareRank.lean:40-89](../../../proof/K28ShortSquareRank.lean#L40-L89) and [K28ShortSquareRank.lean:100-133](../../../proof/K28ShortSquareRank.lean#L100-L133). Consequently

```text
|ker beta| <= 4,    dim ker beta <= 2,
T := span{s_0,...,s_21} subset C[2],    dim T >= 20.
```

The final theorem proves only `20 <= dim C[2]` and `2^20 | h_K`, not equality or generation, as its own statement and comment say in [K28ActualTwoTorsionShort.lean:2125-2132](../../../proof/K28ActualTwoTorsionShort.lean#L2125-L2132) and [K28ShortSquareRank.lean:137-151](../../../proof/K28ShortSquareRank.lean#L137-L151).

## 2. The quotient obstruction is essential

Let

```text
B = C/2C,    q : C -> B,    phi = q|C[2],    t_i = q(s_i).
```

For finite abelian `C`, `dim C[2] = dim B`, but this equality does not make `phi` an isomorphism. Indeed

```text
ker phi = C[2] intersect 2C.
```

On a cyclic 2-primary summand `Z/2^e`, `phi` is an isomorphism when `e=1` and is zero when `e >= 2`. For `C = Z/4`, both dimensions are one and `phi = 0`. The source defines `twoRank` specifically as `dim C[2]` in [ClassCountIndexReduction.lean:80-95](../../../proof/ClassCountIndexReduction.lean#L80-L95), and its `Z/4` calculation begins at [ClassCountIndexReduction.lean:139-176](../../../proof/ClassCountIndexReduction.lean#L139-L176).

Hence independence of short classes in `C[2]` does not imply independence of the `t_i` in `B`, and even the hypothetical equality `T=C[2]` would not imply `q(T)=B` without an elementary 2-primary part (equivalently, surjectivity of `phi`).

Put

```text
p = ordinaryPiModTwo ordinaryPrime : F2^92638 -> B,
V = range p,       r = dim B = dim C[2],       v = dim V.
```

Actual full row relations imply `v <= 20`, not `V=B`; see [K28OrdinarySemanticCompat.lean:248-273](../../../proof/K28OrdinarySemanticCompat.lean#L248-L273). The certified selected rows suffice for the same literal right-kernel calculus by [K28CertifiedRowKernel.lean:221-267](../../../proof/K28CertifiedRowKernel.lean#L221-L267). Neither theorem locates any `t_i` in `V`.

## 3. Exact pair-graph and character restrictions

Suppose a future candidate for an unordered pair `e=(i,j)` has been completed to a **real class certificate**

```text
t_i + t_j = p(y_e) in V,       y_e in F2^92638.                 (1)
```

For an actual short-pair product, this must come from a fractional-ideal identity up to an explicit principal ideal, with every odd-support prime identified with the genuine `HeightOneSpectrum (ringOfIntegers K)` object and its retained index. A reduced ideal name, hash, or numeric `(p,root)` label is not enough. The existing selector bridge likewise requires a separate genuine `hclass` equality before it connects square roots to `ordinaryPi`; see [K28ClassTwoTorsionBridge.lean:306-337](../../../proof/K28ClassTwoTorsionBridge.lean#L306-L337).

### Membership propagation

In `B/V`, equation (1) says `bar(t_i)=bar(t_j)`. Therefore:

* The only general solutions are constant on each connected component of the verified pair graph.
* One direct membership `t_b in V` anchors its whole component and proves `t_i in V` there. If `H` is the unsigned incidence matrix of a simple graph on the 22 vertices, its row rank over `F2` is `22-c` and the kernel of `H` consists of the `c` component-constant vectors (isolated vertices included).
* A spanning connected graph needs no special shape; 21 tree edges suffice. Twenty edges on 22 vertices have at least two components, so recovering all 22 individual memberships requires at least two independent anchors (or other relations). An odd cycle adds no constraint: a constant value already satisfies every edge equation.

Thus pair-only evidence cannot generally be converted into even one individual short-class membership. This is an exact algebraic obstruction, not a search-size issue.

### Dual-kernel values

Let `chi` be a genuine localized character, `f = characterEvaluation chi`, and let `d_i` be its value on the transported `t_i`. Then (1) gives the exact linear system

```text
H d = Y f,                                                     (2)
```

where `Y` has rows `y_e`. All certified row relations also give `f = Nmod*c`; see [K28LocalizedMod2Characters.lean:109-200](../../../proof/K28LocalizedMod2Characters.lean#L109-L200). If `chi` lies in `ker characterEvaluation`, then `f=0`, so (2) reduces to

```text
d_i = d_j  on every verified edge.
```

One needs a zero basepoint in every component, or another independent parity relation, to force all `d_i=0`. A known **nonzero** basepoint does not help vanishing: over `F2` there is no scalar normalization that removes the remaining component-constant value. Moreover, `Nmod` having twenty independent columns is only a statement about the literal right-kernel parametrization, [K28RightKernelBounds.lean:8-39](../../../proof/K28RightKernelBounds.lean#L8-L39). The proved inclusion is `range characterEvaluation <= range Nmod`, not equality with all candidate vectors, [K28LocalizedMod2Bound.lean:92-98](../../../proof/K28LocalizedMod2Bound.lean#L92-L98). A nonzero character invisible on `V` is not killed merely by choosing `c=0`.

The residue matrix from section 1 supplies no additional values for `d`: its Legendre symbols act on field elements, whereas `d_i` evaluates a class-group character. A new Kummer/class-field identification, with its actual arithmetic hypotheses, would be needed to connect them.

## 4. When pair membership plus rows would prove surjectivity

The following criteria are rigorous and avoid class-number equality, full factor-base completeness, and GRH.

### A. Twenty independent quotient images plus an ambient upper bound

Suppose 20 verified pair classes satisfy (1), and let `Q` be their coordinate matrix. The necessary and sufficient independence condition is

```text
rank_B (p o Q) = 20,
```

equivalently, their 20 class vectors in `B` have a nonzero 20-by-20 minor of evaluations by global `F2`-characters, or no nonzero binary combination lies in `ker p`. Together with certified row relations this yields `20 <= v <= 20`, hence `v=20`.

If one separately proves `r <= 20`, then `r=20=v` and `V=B`, so `p` is surjective. **Literal rank of `Q`, or even full rank of the stack of `Q` with the raw relation matrix, is not enough:** raw rows are known only to be contained in `ker p`, not to equal it. Independence must be modulo the actual class-map kernel. Similarly, independence in `C[2]` is insufficient; it must be independence after applying `q`.

### B. Whole short-image coverage

More directly, if verified pair/direct relations prove

```text
q(T) subset V       and       q(T) = B,
```

then `V=B`. Certified rows subsequently give `r=v=20`. No separate class-number comparison is used in this implication.

One sufficient way to obtain `q(T)=B` is to prove both `T=C[2]` and that `C{2}` is elementary. The same criterion works with the span of verified pair classes in place of `T` if that span exhausts `C[2]`. This shows why an exhaustion theorem can replace the ambient upper bound, but a 20-dimensional lower-bound subspace cannot by itself do so.

### Countermodels to stronger claims

1. Already for `C=Z/4`, with `V=0` (which is consistent with the dimension bound), a nonzero dual character on `B` vanishes on `V` while the unique nonzero `s in C[2]` has `q(s)=0`. In `C=Z/2` the analogous value can instead be one. Thus class-two-rank and square-ideal facts alone do not constrain dual values on short inputs uniformly.
2. Let

   ```text
   C = (Z/2)^20 xor Z/4,       V = (Z/2)^20 xor {0} subset B.
   ```

   Then `r=21`, `v=20`, and one can have 20 independent verified pair images spanning `V`. All row-relation/rank-20 bounds can hold, and the nonzero character supported on the last `B`-coordinate vanishes on `V`; nevertheless `V != B`. This defeats the proposed inference even when the quotient-independence condition in A is satisfied but no ambient upper bound is supplied.
3. In `B/V`, choose an arbitrary common nonzero value on a connected pair graph and define the component's short residues accordingly. Every pair equation holds although no vertex has zero residue. This is the elementary model showing why an odd cycle or a connected pair graph without a basepoint cannot force individual membership or character vanishing.

These are abstract group countermodels to the proposed implications, not computations about K28.

## 5. Current evidence and remaining input

The accepted bounded direct run reports `0/22 reduced ideals cleared` and explicitly disclaims nonmembership in [batch/README.md:3-14](../../../research/elkies28-rank/generation/short-class-representation/batch/README.md#L3-L14). The guarded pair replay completes all 231 pairs with zero cleared, but describes only failure of the tested reduction/factorization at the bound in [batch-pairs-flat/README.md:54-65](../../../research/elkies28-rank/generation/short-class-representation/batch-pairs-flat/README.md#L54-L65). Lines 83-90 of that report also note that a future cleared candidate would still need the genuine ideal-class/root/retained transport. So neither run supplies an equation (1), a basepoint, an independence minor, or a negative generation theorem.

The remaining route still needs actual ordinary square generation, or genuine vanishing of the localized evaluation defect. The imported endpoint keeps those inputs separate and explicit in [K28OrdinaryRankGeneration.lean:130-139](../../../proof/K28OrdinaryRankGeneration.lean#L130-L139) and [K28LocalizedFiveEndpoint.lean:46-53](../../../proof/K28LocalizedFiveEndpoint.lean#L46-L53). This review supplies no such arithmetic input, no hidden `hgen`, and no new Lean theorem.
