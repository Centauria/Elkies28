# Cache accounting

`replay.sh` freshly rebuilds every source listed in `sources.sha256`. These are
six AwayTwo dependencies, three R48 modules, R47's implementation, and the two
new candidate modules.

For the transitive dependencies of R47, `R47PATH` is read unchanged from
`.ultramath/smx5q390f/m5/lean-path.txt`. This is deliberate reuse of accepted
independently replayed caches, not a claim that those dependencies were rebuilt
here. The new build directory is prepended, so the R48 and R47 modules compiled
by this replay shadow the older copies.

Key reused objects are hashed in `reused-cache-objects.sha256`:

- R38 `RealPlaceFullRayTransport.olean`;
- R40 `SelectedPrimeNormalizedProducer.olean`, `DyadicClassRepair.olean`, and
  their transitive normalization/lift objects on the same recorded path;
- `NormalizedCoefficientIdealBridge.olean`;
- `FullRayGroupRingTransport.olean`, `FullRayGroupRingPrincipal.olean`, and
  `FullRayPrincipalCorrection.olean`.

Their accepted source hashes and provenance remain recorded in R47's
`DependencySources.sha256` and R38/R40's independent replay receipts. No cached
object is counted as a new arithmetic result of this member. A full clean R47
transitive rebuild was not run; R47 itself and every R48 source used here were
rebuilt.
