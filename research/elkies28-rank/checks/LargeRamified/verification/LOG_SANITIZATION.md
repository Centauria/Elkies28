# Verification-record sanitization

The tracked verification records are compiler/audit outputs, not proof inputs.
Machine-specific path prefixes have been replaced by `<WORKSPACE>`,
`<DEPENDENCY_ROOT>`, and `<USER_HOME>`.  The theorem statements, Lean
signatures, diagnostics, exit statuses, and `#print axioms` output are left
unchanged.

`sanitize_verification_logs.py` performs this deterministic redaction only on
already tracked `.log`, `.jsonl`, and `.verified.json` records.  Before changing
a record it saves the original bytes under the ignored
`local-replay/raw-log-archive/` directory.  The script's default mode is a dry
run; use `--apply` to reproduce the redaction locally.

For a mathematical recheck, use the Lean sources and the independent replay
scripts rather than treating these records as evidence by assertion.  The raw
logs are not needed to compile the sources.
