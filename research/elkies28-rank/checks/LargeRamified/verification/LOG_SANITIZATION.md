# Verification records

Raw branch-generated compiler logs and replay streams were removed in the
standalone commit `911870d`; they are not proof inputs and are not required for
compilation.  The tracked evidence is the Lean source, the final audit source,
and the independent replay scripts.

`sanitize_verification_logs.py` is retained only as an optional local utility
for older records.  It is not run by the proof or replay scripts.  Any raw logs
or archives under `local-replay/` remain ignored local artifacts.

For a mathematical recheck, use the Lean sources and the independent replay
scripts rather than treating historical records as evidence by assertion.
