# Replay dependencies

The K28 mathematical source closure is tracked in this repository.  A fresh
Lean check additionally needs the pinned compiler/dependency installation used
by the replay scripts:

- Lean toolchain: `leanprover/lean4:v4.36.0`
- Lean commit: `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
- mathlib commit: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- dependency lock SHA-256: `092dd8b788bf0f0b3bf750c9d2ecfbf0acfc821d536ff72ce07185a094870a3c`

The default `DependencyPackage` is the local `Elkies28LinearCertMaterials`
installation.  It supplies `OUTPUT/DEPS` and the graph-builder/meter scripts;
it is not a source of K28 class-group assumptions.  Select another installation
with:

```powershell
./research/elkies28-rank/checks/LargeRamified/replay-final-audit.ps1 `
  -DependencyPackage <path-to-Elkies28LinearCertMaterials> -Jobs 2
```

All K28/CFT Lean source modules needed by the final target are tracked here.
The Python generators are not needed to compile the resulting Lean certificates.
Raw compiler logs and build products are intentionally local-only.
