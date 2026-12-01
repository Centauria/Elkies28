# Direction A audit: trivial character, Dedekind continuation, and reflection

## Verdict

There is a **scoped Lean-interface defect**, not a counterexample to the mathematical report. `LiteratureERH.totallyReal_poleRemovedZeta` does **not alone** formalize the Dedekind-GRH input needed by Bach/BDF: it proves nonvanishing of a particular entire Hecke continuation only on `Re s > 1/2`, with no exported critical-strip reflection. Moreover, pinned Mathlib's `NumberField.dedekindZeta` is a raw `LSeries`, so rewriting the public conclusion globally as `(s-1) * NumberField.dedekindZeta` would be unjustified.

This is repairable. The report's printed Corollary 1.2 supplies exactly the missing mathematical argument. `CriticalStripCertificate.lean` checks that argument's precise algebraic application, including the actual gamma factors. It leaves only the analytic identification premises listed below. Thus a consumer citing the report's Corollary 1.2 has a valid mathematical route; a consumer citing only the seven public Lean declarations must supply the bridges before claiming Dedekind GRH.

All sources below are at commit `c578e9b1b80b7d649bde82eb8f0ff02d176ae301` (verified with `git rev-parse HEAD`). Let `R = .scratch/literature/erh-totally-real` relative to the project root.

## 1. Exact public statement and what the report excludes

`R/main.lean:42-47` states

```lean
theorem totallyReal_poleRemovedZeta
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0
```

It has no conclusion mentioning `NumberField.dedekindZeta`, no condition `0 < ρ.re`, no statement for `ρ.re < 1/2`, and no functional-equation conclusion. The other six public theorems do not package that reflection either.

This is not an inference from a missing-name search alone. Report Appendix A.3 (printed page 70; text extraction around lines 3960-3990) presents the informal table identifying this theorem with `(s-1)ζ_k(s)`. Appendix A.4, **“What the certificate does not cover”** (printed page 71; extraction lines 4004-4015), expressly excludes “the elementary consequences drawn in the introduction from nonvanishing in the half-plane,” including “the reflection of zeros by the functional equation, which places the zeros in the critical strip on the line Re s = 1/2.” Hence the Bach/BDF critical-strip assertion is outside the seven-theorem Lean certificate as published.

By contrast, printed page 3, Section 1.1, equations (1.2)-(1.3) and Corollary 1.2, gives the mathematical theorem: the trivial character identity, followed by the functional equation, puts every zero in the open critical strip on `Re s = 1/2`. The audit therefore does **not** claim the ERH report is mathematically insufficient.

## 2. Trivial-character specialization: exact, but only a continuation interface

Write

```text
P_F = New.entireRayHeckeL F (New.normRayClassChar F (1 : DirichletCharacter ℂ 1)).
```

`R/lean/Lib/Analytic/HeckeHalfPlane.lean:275-277` computes the character on ideals. Lines 302-316 define `IsEntireRayHeckeL` by entire differentiability plus the pole-removed ideal series **only for `1 < s.re`**; `entireRayHeckeL` chooses the unique such function. These are not gamma-completed functions (also stated in `R/README.md` and the header of `main.lean`).

For modulus one there is no hidden finite Euler correction: the character is the principal unit character, and report eq. (1.4)'s product over primes dividing the modulus is empty. Consequently the ideal series is exactly the Dedekind series on `Re s > 1`. The general principal-character code at `HeckeHalfPlane.lean:428-454` shows both the relevant right-half-plane identity (`htrivial`, lines 439-447) and the `finiteEulerCorrection` that can occur for a general modulus (`hL_eq_zeta`, lines 448-454). One must not carry that general correction into the modulus-one specialization, nor forget it when generalizing away from modulus one.

Therefore the correct object for reflection is a **meromorphic continuation** `Z_F` satisfying

```text
P_F(s) = (s-1) * Z_F(s)       (s ≠ 1),
Z_F(s) = Dedekind series(s)    (Re s > 1).
```

Equivalently one may define the continuation away from 1 by `P_F(s)/(s-1)` and prove the right-half-plane series agreement. The value at 1 is the residue, not a zero value of `Z_F`.

### Raw-`LSeries` hazard

At the manifest's pinned Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/NumberTheory/NumberField/DedekindZeta.lean:43-48` defines

```lean
def dedekindZeta (s : ℂ) :=
  LSeries (fun n ↦ Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) s
```

(raw source independently fetched at that exact revision). Mathlib's `LSeries.Basic.lean:159-166` documents and defines the value as the sum if absolutely convergent and 0 otherwise. This raw definition is not the meromorphic continuation `Z_F`. In particular, `P_F = (s-1) * NumberField.dedekindZeta F` is available from the above interface only on `Re s > 1`, not as a global identity to feed Bach/BDF. Any proposed global rewrite between these expressions is the concrete mismatch found here.

## 3. Functional equation and exact gamma normalization

Report eq. (1.2) uses

```text
Ξ_F(s) = s(1-s) |discr F|^(s/2)
           Γℝ(s)^r₁ Γℂ(s)^r₂ Z_F(s),
Γℝ(s) = π^(-s/2) Γ(s/2),
Γℂ(s) = 2 (2π)^(-s) Γ(s),
```

and eq. (1.3) says `Ξ_F(s) = Ξ_F(1-s)`. These are the same `Complex.Gammaℝ` and `Complex.Gammaℂ` conventions used in `R/lean/Lib/Analytic/AbelianDedekindZeta.lean:59-80`.

The latter declaration, `New.exists_completedDedekindZeta_fe`, is useful but is **not by itself the needed bridge**. It produces some `Λ` differentiable away from 0 and 1, proves `Λ(s)=Λ(1-s)` away from 0 and 1, and identifies `Λ` with the gamma-times-raw-Dedekind expression only on `Re s > 1`. It neither mentions `P_F` nor exports a global/critical-strip identity to the continuation. An identity-theorem step on a connected domain (for example `{0 < Re s} \ {1}`) remains necessary to identify its analytic continuation with the trivial-character one.

## 4. Checked application lemma and its remaining premises

`CriticalStripCertificate.lean` compiles with the VM's Lean 4.33.1. Its main specialized theorem is

```lean
theorem dedekind_criticalStrip_of_report_data
    (Z P Ξ : ℂ → ℂ) (D : ℂ) (hD : D ≠ 0) (r₁ r₂ : ℕ)
    (hP : ∀ {s : ℂ}, 1 / 2 < s.re → P s ≠ 0)
    (hPZ : ∀ {s : ℂ}, s ≠ 1 → P s = (s - 1) * Z s)
    (hΞ : ∀ s : ℂ, Ξ s =
      (s * (1 - s) * D ^ (s / 2)) *
        (Complex.Gammaℝ s ^ r₁ * Complex.Gammaℂ s ^ r₂) * Z s)
    (hfe : ∀ s : ℂ, Ξ s = Ξ (1 - s))
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    Z ρ = 0 → ρ.re = 1 / 2
```

The instantiation for each relevant totally real field `F` is now exact:

* `hP` is `LiteratureERH.totallyReal_poleRemovedZeta F` with `P := P_F` (conditional on the report's three literature declarations);
* `D` is the nonzero complex cast of `|discr F|`, and `r₁,r₂` are its real/complex place counts;
* **Premise A (`hPZ`)**: identify `P_F` with `(s-1)Z_F` for the actual meromorphic continuation `Z_F`, away from 1. Modulus one makes the finite Euler product empty, as checked above. Pinned source gives the series half of this on `Re s > 1`; no global raw-`LSeries` rewrite is permitted.
* **Premise B (`hΞ`, `hfe`)**: supply the completed functional equation for that same continuation. Printed eqs. (1.2)-(1.3) are an exact published source. In Lean, `exists_completedDedekindZeta_fe` supplies a candidate `Λ` and reflection, but the analytic identification with `P_F,Z_F` on the needed domain remains to be packaged.

No other algebraic or gamma-factor premise remains. `dedekind_xi_factors_ne_zero` proves nonvanishing of both factor groups throughout `0 < Re s < 1`: `s` and `1-s` are nonzero, the discriminant `cpow` is nonzero, and the gamma factors are nonzero in the positive-real-part half-plane. The main proof treats `Re ρ > 1/2` directly using `hPZ`; for `Re ρ < 1/2` it reflects `ρ` to `1-ρ`, where `1/2 < Re(1-ρ) < 1`, and cancels all completed factors. Boundary cases are intentionally not asserted.

This applies uniformly to every totally real unramified quadratic extension `F`; no separate mixed-signature Hecke-character theorem is needed. It establishes exactly

```text
0 < Re ρ < 1  and  Z_F(ρ)=0  ⇒  Re ρ=1/2,
```

which is the Dedekind-GRH statement relevant downstream, not merely half-plane nonvanishing.

## 5. Verification record

Run from `.ultramath/smx4g9qm5/m2`:

```sh
lean CriticalStripCertificate.lean
```

Result (also in `.scratch/critical-strip-build.log`): all three theorems depend only on `[propext, Classical.choice, Quot.sound]`. There are no custom axioms, compiled placeholders, opaque shortcuts, or decision-procedure escapes in the file. The upstream 4.36 project was not rebuilt; this is the requested focused source/interface audit plus a small independent Lean check.

The residual literature axioms of `hP` are unchanged. They still block calling the eventual Elkies result standard-axiom-only until their published proofs are formalized/discharged; they are not the basis of the interface finding above.
