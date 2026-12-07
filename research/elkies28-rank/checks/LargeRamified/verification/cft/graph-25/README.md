# CFT source repair and replay (graph-25)

The six promoted files are copied byte-for-byte from the source tree used by the
private CFT replay.  The replay graph was run with the pinned Lean 4.36 and the
project dependency manifest.

The private CFT replay completed with `total=81`, `succeeded=81`, `failed=[]`,
`not_started=0`, and `finish exit_status=0`; its raw machine-specific logs and
receipts remain local-only.  The promoted CFT source files and the final K28
source audit are the tracked artifacts.

The QHF source SHA-256 is
`061bd9617303be1f2e39391adfc5730dc51b6e463b4f6682dac94209271c25bc`.
The Albert–Brauer–Hasse–Noether source SHA-256 is
`604311fe880094b976c4f81e2cf6d13b4716515de94ede214f7f8ca82f3b1282`.

The final K28 replay is run separately from `replay-independence.ps1` after
promotion, with a fresh source/build/log directory.  The private CFT receipts
are not used as assumptions in the K28 theorem.
