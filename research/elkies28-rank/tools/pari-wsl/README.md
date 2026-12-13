# Bounded, repository-local PARI runtime

This is a local arithmetic-discovery tool, not a source dependency of any Lean
theorem. The Ubuntu `pari-gp` **2.17.3-1 amd64** package was obtained with
`apt-get download`, not installed. It was unpacked under `root/` using
`dpkg-deb -x`; neither the system package database, user profile, another
repository, nor a Lean cache was modified.

The recovered executable `root/usr/bin/gp` reports `[2, 17, 3]`.
Downloaded package (uncommitted): `debs/pari-gp_2.17.3-1_amd64.deb` (4,289 KB
reported by apt). Its SHA-256 is
`aa6cd21f3f3da37bf561c60c3997b0f6b7f2662fa8fe1854f92146ac24b8b389`.

A bounded invocation from the project root, with no shell/profile modification,
is:

```text
wsl.exe -- prlimit --as=2147483648 -- /usr/bin/timeout --signal=TERM --kill-after=10 240 <local-GP-path> -f -q <script-path>
```

Use script-relative paths and a single process. The residual experiments use
`default(nbthreads,1)`, a 256 MiB initial GP stack and a 768 MiB maximum GP
stack. They do **not** call `bnfinit`, compute a global class group, or invoke
GRH. Exact field/ideal identities are checked before discovery output is used.

A successful run of the repaired first candidate script completes with exit
marker 23. Earlier runs, including GP's status 0 despite parser errors and an
internal status 24 marker, are retained as diagnostics only. They supply no
arithmetic claim. Read the final `.result.txt` and its full stdout/stderr rather
than relying on the shell status alone. All runtime binaries/packages remain
ignored by `.gitignore`.
