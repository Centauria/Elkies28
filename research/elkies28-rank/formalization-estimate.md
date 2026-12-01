# Formulating the three external literature inputs in Lean: an effort estimate

**Local planning estimate, not a benchmark, promise, or publication.** Values below
are order-of-magnitude engineering estimates. None of the three proofs has been
reproved or built locally. The deciding cost is the supporting mathematical
library, not the short current axiom declarations.

## Measured starting point

| input | kept primary source | current target-statement size | main substantive dependencies visible in source |
|---|---:|---:|---|
| Yuan–Zhang averaged Colmez | 109-page retained arXiv v3 (2018 theorem; 2023 erratum separate) | `AveragedColmez.lean`: 52 lines | CM models, Faltings metrics, quaternionic Shimura curves, a Gross–Zagier-type analytic/geometric kernel comparison, degenerate terms |
| Dasgupta–Kakde strong Brumer–Stark | 99-page retained authors' 2022 text | `DasguptaKakdeLiteral.lean`: 165 lines | full ray-class dual/Fitting machinery, Ritter–Weiss modules, group-ring-valued Hilbert modular forms, Ribet-style Galois representations, prior arithmetic theorems |
| DKSW dyadic units | 56-page arXiv v1 preprint | `DyadicUnitStatement.lean`: 61 lines | p=2 Ritter–Weiss/generalized local conditions, nonreduced Hecke algebras, generalized Ribet lemma and class formations |

The Axiom report has already supplied literal specialized statements and the
**application** adapters. The underlying proof terms are still exactly the
three External axioms. The statement line counts do not reduce their proofs
to small software edits.

## What “person-months” means in the table

Estimate for the **specialized theorem statements actually consumed by
Axiom**, with a small expert number-theory/Lean team, and assuming that at
least some background theory is already formalized in a compatible environment
or is implemented as shared library work. This is not a claim that those
formal background theorems have already been located. The values count
library construction as well as elaboration/repair, not just kernel run time.

| input | rough specialist effort | why |
|---|---:|---|
| Yuan–Zhang | **12–30 person-months** | hard geometric interfaces plus analytic kernel/height comparison; cannot be completed just by displaying the average formula |
| Dasgupta–Kakde | **8–20 person-months** | broad Hecke/modular-form/Galois and cohomological infrastructure, even though the final dual/Fitting adapters are present |
| DKSW | **4–12 person-months after sharing DK work** | narrower unit conclusion, but p=2 modules/local conditions, generalized Ribet argument and class formations remain substantive |

A shared-library program for all three is therefore of order **24–62
specialist-person-months**, i.e. approximately **2–5 specialist years of
content**. With a 3–5 person suitably expert team and good parallel
library decomposition, **roughly 1–3 years elapsed** is a planning range,
not a deadline. Assertions that it can be completed in a few days/weeks do
not follow from the current evidence.

## Uncertainty excluded from that estimate

If all cited earlier theorems have to be reproved with no extra axioms, the
cost can be substantially higher: **5–10+ expert-years**, potentially more.
In particular, Yuan–Zhang refers to a generalized Gross–Zagier framework,
and DK/DKSW use substantial prior Iwasawa/Ribet/Ritter–Weiss theory. None of
those should be silently converted into new “background axioms” to reduce the
apparent cost. Current source-directory keyword counts are not proof that
such prerequisites are or are not available.

Other major uncertainty: Axiom pins Lean 4.36.0 while this VM originally
provided only 4.33.1. The toolchain setup has since been completed without
changing that default: the matching 4.36 compiler and pinned dependencies have
built the two required layer targets, and the literal adapter and its standard
axiom reports are checked in `checks/DKSW/Lean36/`. This removes the earlier
toolchain/adapter barrier, but is not a complete independent rebuild or full
review of the Axiom main development, nor a proof of its three external
literature inputs. Further toolchain refactoring and the remaining reflection,
BDF and full KSW finite imports toward the actual Elkies target remain outside
the table. The complete Axiom million-line proof itself is not included in an
estimate for only these three external papers.

## Cheapest subprojects versus actual admission

There are two different tasks often confused with formalizing the papers:

* **Package only the current declared statements/adapters:** days to a few
  weeks for detailed statement/source audits and small Lean consumer checks.
  For this project those pieces are already largely complete. They do not
  remove the three extra axioms.
* **Formally prove one particular use without the entire general theorem:**
  this can be cheaper if it has a structural reduction to already formal
  results. It requires an actual proof or reduction and cannot be claimed
  merely by specializing to K28; the current Axiom statements quantify over
  fields/layers/parameters, not one concrete K28 numeral.

## Recommended work before committing to a full formalization sprint

1. Extract the exact theorem-to-theorem dependency graph for each specialized
   endpoint (not the whole bibliography) and check which background results
   already have genuinely independent Lean proofs.
2. Prove one representative theorem from the middle of each proof graph,
   with only standard axioms, rather than first writing thousands of statement
   declarations. This provides an empirical calibration from actual work.
3. Estimate again from that vertical slice. A reasonable discovery/baseline
   window is roughly **2–4 weeks**, not because all three will be done then,
   but to decide whether the shared library and proof style support the above
   range or require a materially larger project.
4. Only then choose a first main line. The current evidence makes Yuan–Zhang
   the largest dependency risk and DKSW a plausible, but still substantial,
   first specialized target after the shared DK framework is understood.

The user has asked to keep this planning and the conditional report local;
no public desk note, PR, or public report branch is part of this estimate.
