# Verified two-character class certificate (m3)

## Exact result

Let `K` be the cubic field from the K28 model, let `S0` contain the 20 primes above
`2,3,5,7,11,13,17,19,48463`, and let `rho1,rho2,rho3` be the three large
ramified classes in `Cl(O_{K,S0})/2`. The derivative ideal identity gives
`rho1+rho2+rho3=0`.

The two explicit global Kummer products in `../m1/chi110.support.txt` and
`../m1/chi101.support.txt` define quadratic characters `chi110` and `chi101` of
the true quotient `Cl(O_{K,S0})/2`, with all 20 small finite places and all real
places split. In the large-prime order

```
(20650099,
 376018840263193489397987439236873583997122096511452343225772113000611087671413,
 315574902691581877528345013999136728634663121)
```

their respective Frobenius rows are `(1,1,0)` and `(1,0,1)`. Hence all three
`rho_i` are nonzero and `dim_F2 span{rho1,rho2,rho3}=2`. This statement does not
use GRH or factor-base generation.

Consequently, **if** the previously separated ordinary-transport/exactness and
GRH small-generation premises establish `g_{S0}<=15`, then the full 26-place
localized rank satisfies `g_S<=13`. That numerical class-rank bound remains
conditional. No unconditional Elkies rank theorem is asserted here.

## Independent replay in this directory

`verify_two_witnesses.py` reconstructs the supports from the vector combinations
`[2,4,14]` and `[2,22]`, sums every integer valuation, XORs all local tables, and
recomputes the three big Frobenius symbols directly. The direct computation uses
the literal model transport `alpha=-(beta+k)/c1`, with
`k=3436517841995946837496929249` and `c1=64023127168000`, and checks both cubic
root identities modulo every large prime.

Results in `verify_two_witnesses.log`:

* `chi110`: 40,292 support rows, 68,091 valuation columns, all valuation sums
  even, all small local bits zero, and big bits `110` by both methods;
* `chi101`: 40,202 support rows, 68,135 valuation columns, all valuation sums
  even, all small local bits zero, and big bits `101` by both methods;
* support hashes respectively
  `cf0e528ee944454a7b5196d6710fa8e3062bc6a5db94f60ebe5c77860495d014` and
  `c814681522523e0169597ed2f34b134cbdbedacb242d3bcf84918d9d5b17ecf7`.

The primitive odd/dyadic tables were inspected but not regenerated in this
replay: at the dyadic places the source uses `idealstar` at `q^5` and `q^3`, with
unit structures `[4,2,2]` and `[2,2]`; the real-place source uses exact rational
root brackets. These tables cover all 90,151 rows possible in the supports.
The big symbols were independently recomputed by m3, not trusted from the table.

I also copied and recompiled `ClassCharacterDimTwo.lean`. Its two theorems
`independent_pair_of_character_evaluations` and
`finrank_span_three_eq_two_of_character_evaluations` elaborate successfully and
print exactly `[propext, Classical.choice, Quot.sound]`. See
`ClassCharacterDimTwo.verify.log` and `ClassCharacterDimTwo.verify.sha256`.
No `sorry`, added axiom, or `native_decide` occurs.

## Scope and remaining premises

The number-field/Kummer/Artin input is still external exact arithmetic, not yet a
K28 Lean theorem. The Lean compile above checks only its abstract linear-algebra
consequence. To obtain the final unconditional rank equality one still needs
(1) K28 Lean import of these global-character facts, (2) removal or disciplined
isolation of the GRH generation/exactness premise for `g_S<=13`, and (3) the
separate actual Kummer-killing functional and its point transport. The two
characters solve the actual `dim W=2` class obstruction; they do not by themselves
close the original unconditional goal.

Additional m3 HNF data: `RepeatedRootHNFCert.gp/.log` proves complete principal
ideal factorizations for the first two repeated-root elements. These are not used
in the character proof. Earlier exploratory dyadic-code files are not used here;
the validated source of local dyadic bits is m1's `relation_dyadic_logs.tsv`.
