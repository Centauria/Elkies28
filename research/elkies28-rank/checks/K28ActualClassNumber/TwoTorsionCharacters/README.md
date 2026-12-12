# Literal two-torsion finite-character replay

**Scope.** This component reproduces finite-field quadratic-character evidence for the candidates

```text
[minus_one, u3, u4, x_0, ..., x_19]
```

in candidate order. The 12 split primes give 36 character coordinates. The verified rank is 22, the two-unit image has rank 2, and the twenty `x_t` have relative rank 20. Every nonempty `x` product is separated from the entire span of the two literal unit characters. The sole aggregate relation is `minus_one`, which is locally trivial because every selected prime is `1 mod 4`.

This is **not** a certificate for 20 real ideal 2-torsion classes. It does not prove the original full prime factorizations, `(x_t) = a_t^2`, principality semantics, the actual class number, ordinary generation, a full unit basis, a Lean global index, or `rank_elkies28`. The necessary remaining ideal work is listed below and in `RESULT.md`.

## Components and trust boundaries

| File | Role |
|---|---|
| `ExportWeights.lean` | Runs the actual `K28ModFourInput.intLane` on existing literal weights; no replacement semantic object, `native_decide`, or custom axiom. |
| `verify_weights.py` | Fresh full `W * rawCSR mod 4` replay for all 2,983,100 entries and all **92,945** raw columns, including all 307 empty columns. |
| `character_probe.py` | Full primary producer: raw norm authentication, deterministic split primes, field maps, all residues, characters, ranks, and relation witnesses. |
| `independent_check.py` | Second, separate residue-by-residue checker of a producer record. It requires a produced primary record and is not silently skipped in full mode. |
| `check_chars_direct.py` | Independently written factorwise third checker. It authenticates the supplied roots/field maps, recomputes all 5,369,580 raw factor characters, links exactly 156,523 native unit-weight tokens to the LF stream, cross-checks the earlier two records, and exhaustively checks all nonzero products. |
| `replay.py` | Public standard-library orchestration, using only the existing `UnitSaturation/replay.py::invoke` receipt helper. It never invokes that sibling's GP proof pipeline. |

There is no import of the primary implementation by either checker. In direct mode the supplied primary is **untrusted candidate input**, not an assertion imported as proof: the third checker determines every character afresh from raw rows and literal weights and compares the resulting complete matrix. The signed unit character is exact under multiplication because it depends only on the integer weight modulo two, including for negative weights. No signed huge-power computation is avoided by an unproved approximation.

## Correct raw objects

The field constants are read from the current `proof/K28Cubic.lean`, not copied into a new constant table. For a root `r` of `h`,

```text
z = iso = -(r + k)/c1
f(z) = ((c1*z + c2)*z + c3)*z + c4 = 0
raw residue = a + b*z
```

There is **no** `f(c1*z)` substitution, no coefficient enumeration in the wrong direction, and no `dn` divisor in the candidate element. For each raw input row the homogeneous numerator is checked exactly, and on each finite embedding:

```text
product(different (a+b*z) residues) * dn = NN (mod q)
product(different (a+b*z) residues) * c1^3 = homogeneous_numerator (mod q)
```

Every used residue is nonzero before a Legendre character is evaluated. All comparisons use integers; no floating point is used.

## Inputs and outputs

Only CPython 3.12's standard library is required for the character component. A fresh literal-weight export queries the pinned Lake environment for native Lean and its dependency paths, then invokes native Lean with `--root` and `-j1 --run ExportWeights.lean`, without a whole-library build. There is no uv, Bash, Conda, M4RI, GP, or BNF call.

The large input data and proven unit-weight streams are **not vendored**. In the reviewed workspace the real inputs are:

```text
--raw-input .scratch/k28-odd-primary-index/unit-full-input-20261211-102429-763/RelationInput.txt
--raw-csr   .scratch/k28-odd-primary-index/unit-full-input-20261211-102429-763/RelationInteger.csr
--unit-data .scratch/k28-odd-primary-index/unit-public-full-20261211-102429-763/raw
```

`--unit-data` must contain `pilot-support.txt` and `valuation-auth/v3-01.gp` through `v3-08.gp`, plus `v4-01.gp` through `v4-08.gp`. The direct checker reads the native GP files as **literal text records**; it does not run GP. It reconstructs the exact LF stream in memory and checks SHA256

```text
88fc5090a979c6f6b4b9d127d535f883f0ec71b8719785e20cf88941e93ae114
```

`--output` is required and must be a new private output directory. Use a fresh path below `.scratch/k28-two-torsion-characters-public/`. Generated weights, JSON, and logs belong there, **not in Git**. The public directory itself contains no raw input or runtime result cache.

## Fresh full replay (default)

From the repository root, invoke native Python 3.12 directly. `NATIVE_PYTHON312` below denotes that executable, not the `.venv` forwarder. On the reviewed machine the child selected by the script is `C:\Users\centa\scoop\persist\uv\python\versions\cpython-3.12.14-windows-x86_64-none\python.exe`.

```text
NATIVE_PYTHON312 -B research/elkies28-rank/checks/K28ActualClassNumber/TwoTorsionCharacters/replay.py --raw-input .scratch/k28-odd-primary-index/unit-full-input-20261211-102429-763/RelationInput.txt --raw-csr .scratch/k28-odd-primary-index/unit-full-input-20261211-102429-763/RelationInteger.csr --unit-data .scratch/k28-odd-primary-index/unit-public-full-20261211-102429-763/raw --output .scratch/k28-two-torsion-characters-public/FRESH_FULL_OUTPUT
```

Native Lean and Lake are also required for the default fresh weight export. The optional `--lean-root PATH` explicitly supplies the `build/lib/lean` tree containing separately replayed fixed-import objects, including `K28ActualModFourMath`. It is verified for that object and retained in the replay manifest; no private build root is chosen silently. If it is omitted, an ordinary complete project build supplies the imports. It is an **import-cache boundary**, not a claim that the whole fixed dependency closure was rebuilt by this wrapper. An explicitly supplied `--weights PATH` skips the Lean export, but still reruns the full raw CSR check.

The default explicitly prints and performs these stages:

1. a fresh Lean export, unless `--weights PATH` explicitly supplies a prior export;
2. a fresh full raw-CSR check even when a prior weight export is supplied;
3. the primary producer (`03-primary-producer`);
4. the independent residue checker (`04-independent-residue-checker`);
5. the direct third checker (`05-direct-factorwise-checker`).

The primary q policy is fixed to `q = 1000001137 + 12*k`, `k <= 5000`, at most 12 accepted split primes, with early stop at rank 22. One split q gives only three coordinates, and every accepted local matrix in this result has rank 2. Ten accepted q therefore left unresolved unit-relative degeneracies, motivating the explicitly bounded extension to at most 12. There is no unlabeled prime scan or timeout.

## Explicit verified-primary checker continuation

To replay the fast third checker without claiming to have run the producer again:

```text
NATIVE_PYTHON312 -B research/elkies28-rank/checks/K28ActualClassNumber/TwoTorsionCharacters/replay.py --mode direct-check --verified-primary .scratch/k28-two-torsion-characters/full-replay-20261211-1429/primary-characters.json --weights .scratch/k28-two-torsion-characters/literal-weights.txt --raw-input .scratch/k28-odd-primary-index/unit-full-input-20261211-102429-763/RelationInput.txt --raw-csr .scratch/k28-odd-primary-index/unit-full-input-20261211-102429-763/RelationInteger.csr --unit-data .scratch/k28-odd-primary-index/unit-public-full-20261211-102429-763/raw --output .scratch/k28-two-torsion-characters-public/FRESH_DIRECT_CHECK_OUTPUT
```

The manifest says `fresh_producer=False` in the command log and performs a fresh raw-CSR check plus a fresh complete direct character computation. It does not copy an old log and call it a new producer run. The similarly explicit `--weights PATH` continuation still reruns every raw column; omit it to obtain a new Lean export.

`--preflight-only`, when requested, does only environment checks, small exact algebraic tests, weight-header inspection, and all 12 supplied root/raw-field-map checks. It writes a manifest marked `preflight_only=true` and `stage=preflight-only-complete-not-a-character-result`. It is not a character or ideal result.

## What remains for actual ideal-class independence

This component supplies finite-field character data only. It does not itself prove full principal valuations, square ideals, or an ordinary class-group rank. The separate `../RealTwoTorsionIdeals/` component replays all 73,924 literal used rows and their explicit half-ideal data; it is not a selector-class identification.

The further concrete Lean integration must retain the following distinctions:

1. Import those certified square ideals with all signed residual factors, rather than deleting the factors or identifying them with the ordinary selectors.
2. Construct the actual 36 `K28RootDatum.Datum` values and prove the raw field-element membership/evaluation formulas in the already formalized valuation-zero local carrier. The Python evaluation is not a ring homomorphism from the characteristic-zero number field to a finite field.
3. Prove the unit-square cover from Dirichlet rank two and the explicit non-square checks for `-1,u3,u4`, without asserting that these are a full fundamental-unit basis or that their full unit index is known. Every selected q is 1 modulo 4, so the four tested {u3,u4} character classes already represent the eight {-1,u3,u4} combinations.
4. Convert the exhaustive relative-rank receipt into `binaryModularSquareCharacterSeparation`, including nonzero raw residues and the negative signed unit exponents, and then invoke the existing generic injective-class bridge.

With those separately supplied objects, the existing generic square-ideal/local-character lemmas can yield an ordinary 2-rank lower bound and divisibility of the actual class number. **The concrete Lean instantiation has not been performed by this folder. Neither this result nor that proposed lower bound determines the exact ordinary class number.** In particular, no h=n, h<=2^21, ordinary generation, full regulator, numerical global Lean index, kernel exactness, or rank_elkies28 result is claimed.
