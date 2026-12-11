# K28 selected minor quotient: CRT exploration and replacement replay

The [native strict-bound replay](<../K28GlobalIndex/RESULT.md>) supersedes the CRT route **for the external global index**. It verifies the exact primitive row-4 identity, nonsingularity, and a strict determinant bound on the specified selected minor, then combines those with the independent binary rank certificate. It obtains the complete matrix quotient of order `2^20` without accepting any CRT receipts. It does not prove a Lean numerical theorem or identify the actual ordinary class group.

## Historical candidate and incomplete independent check

The selected square row list is `v2minor.ids`, not the alternate minor used for the mod-3 check. The all-row tape and shorter restricted-to-minor tape are distinct. The [external result](<../K28GlobalIndex/RESULT.md#replay>) records the exact input identities; the production-side candidate source is [PrivateDixon.cpp](<PrivateDixon.cpp>).

The campaign had 1,381 modular receipts. Exact centered CRT reconstruction on those receipts, with the determinant upper bound and the primitive-row denominator, gave the candidate `det(B)/d = -0x100000`. That computation checks the residue identities and uniqueness bounds, but it does **not** by itself independently regenerate the supplied determinants. The separate new native FLINT audit covered only a prefix; a later attempt failed on resource/I/O errors. Do not use the partial CRT campaign to claim a certified sign or a fresh full independent CRT calculation. The absolute adjusted determinant and the full quotient order now follow without CRT from the strict-bound path.

The modulus list, projected formulas, and checkers remain development tools. Candidate generation, full arithmetic verification, and kernel import are separate; the last is still **NOT YET**.
