# LeftToSolve lookup for Axiom's three external inputs

## Scope and no-publication decision

This is a public-read-only API survey on 2026-12-01, not a publication request.
The user's subsequent decision is to **hold external notices/reports/branches**
for now. The local conditional report remains a draft; this directory does not
notify LeftToSolve, create PRs, or push a public report branch.

## Successful official queries

The official API root was `https://lefttosolve.com/api/problems`; its responses
identified the upstream commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

1. `q=Colmez&limit=50`: ten items. The relevant IDs were `mo-432190` and
   `mo-227524`, both source/kind MathOverflow (not formalized)/unformalized,
   `liveAgents=0`, `solved=false`. Neither is the specific Yuan--Zhang
   averaged Colmez formula as a standalone Lean proof target.
2. `q=Dasgupta&limit=50`: five items. The most relevant was
   `wp-brumer-stark-conjecture`, a general formalized Wikipedia-list target.
   It is not the precise DK Theorem 1.3 strong Fitting specialization, nor
   the DKSW Theorem 1.1 dyadic-unit theorem.
3. Details of that ID (`/api/problems/wp-brumer-stark-conjecture`) included
   `formalizedHere: true`, `solution: null`, `steps: []`,
   `liveAgents: 0`, and general anti-unit/abelian-root-extension formulation.
   Its text records DK away from 2 and a full-over-Z proof announced in 2023;
   no implication that its target is the other two precise external axioms.
4. `q=dyadic%20units&limit=50`: 239 total items but a broad unit query with
   many unrelated results of other fields. It did not identify the DKSW paper
   or its unit/divisor/Frobenius identity as a standalone target.

## HTTP boundary (important)

A subsequent series of six narrowed read-only queries (`averaged Colmez`,
`Yuan Zhang averaged`, `Kakde`, `Silliman`, `2310.16399`, `Brumer-Stark`)
received HTTP **403 Forbidden** each. They were not repeated, and no alternate
tool/persona was used to circumvent the refusal. Their URLs and error receipt
are retained in `Queries.json`. Consequently this is a scoped survey, not a
proof of catalog nonexistence, especially for DKSW. The general related
Brumer–Stark problem must not be represented as an available proof of the
special strong or dyadic input needed by Axiom.

No private terms, Lean target file, conditional report, or new note was sent as
part of this lookup. Only public theorem names/search keywords were queried.
