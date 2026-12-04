# Wrong-element counterexample in early residue evidence

An independent GP replay of `.scratch/CheckRelationIsomorphism.gp` passed in
0.02s with the donor source/log hashes unchanged. It proves
`iso=-(x+k)/c1`, checks this differs from `x` and from `1-3*x`, and checks
`nfeltnorm(a+b*iso)=nn/dn` for the first full-relation row while the wrong
`a+b*x` norm differs. At p=20650099 the normalized residue is 3144846,
whereas the previous evaluation algebra produces 4069332.

Thus the preceding `a+b*r` parity table cannot certify localized class
nonvanishing. That defect concerns the later sign/evaluate script, not the
original HNF principal-ideal relation computations (which used `iso`), nor
the checked 26-place theorem. It does not determine whether the three actual
classes vanish. Fresh residue computations must use the true iso and handle
zero valuations/principality conditions. No g_S<=13 or rank theorem follows.
