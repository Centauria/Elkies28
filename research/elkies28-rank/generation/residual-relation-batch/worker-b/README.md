# Residual relation batch — worker-b (k=17..32)

Bounded exact external arithmetic only; no Lean/GP was launched, and no generation theorem follows.

Inspected **14** non-scalar positions; exact accepted count **14**.
Tool/literal failures: **0**.
CPU before serialization: **0.546875 s**.

| k | certified position | source | raw | selected | small | deleted | cofactor | accepted |
|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| 17 | 83435 | 144030 | — | — | — | — | — | skipped scalar |
| 18 | 83436 | 109300 | 23 | 14 | 9 | 0 | 1 | True |
| 19 | 83437 | 100165 | 21 | 12 | 9 | 0 | 1 | True |
| 20 | 83438 | 67279 | 21 | 12 | 9 | 0 | 1 | True |
| 21 | 83439 | 62450 | 21 | 11 | 10 | 0 | 1 | True |
| 22 | 83440 | 86721 | 21 | 12 | 9 | 0 | 1 | True |
| 23 | 83441 | 38399 | 21 | 13 | 8 | 0 | 1 | True |
| 24 | 83442 | 39369 | 20 | 12 | 8 | 0 | 1 | True |
| 25 | 83443 | 73163 | 20 | 11 | 9 | 0 | 1 | True |
| 26 | 83444 | 110028 | 22 | 13 | 9 | 0 | 1 | True |
| 27 | 83445 | 84352 | 20 | 11 | 9 | 0 | 1 | True |
| 28 | 83446 | 105124 | 22 | 13 | 9 | 0 | 1 | True |
| 29 | 83447 | 99399 | 21 | 13 | 8 | 0 | 1 | True |
| 30 | 83448 | 32615 | 21 | 13 | 8 | 0 | 1 | True |
| 31 | 83449 | 70298 | 19 | 11 | 8 | 0 | 1 | True |
| 32 | 83450 | 148020 | — | — | — | — | — | skipped scalar |

## Interpretation and reproduction

Acceptance requires the complete literal signed norm and support-prime factorization (unit remaining cofactor), actual CSR decode and inverse/keep checks, actual Datum roots and translated roots, norm valuations equal to nonzero selected signed coefficients, explicit SmallNine entries, and finite selected-prime injectivity. Every failure is listed in `discovery.json`; no impossibility assertion is made.

Run from the repository root in one ordinary Python process:

```powershell
$py = 'C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe'
& $py -B research/elkies28-rank/generation/residual-relation-batch/worker-b/pilot.py
```

The bare `python` command resolves to a non-working WindowsApps stub on this host; use the explicit bundled interpreter shown above.
The script writes `discovery.json`, `validation.json`, and this report. Full exact records, all literal input paths with byte counts/SHA-256 hashes, failures, resources, and the actual probe/table agreement are in `discovery.json`. The pre-existing k0 proof is separate evidence, not a theorem generated here. No ordinary integral row relation, `hgen`, ordinary `PiModTwo` surjectivity, or mod-two generation is asserted.
