# Bounded short-unit index — NOT full saturation or class number

This directory records a corrected bounded component: genuine ring units,
rank-two subgroup log determinants, and all index-prime exclusions through 151.
It does **not** prove `I≤151`, `I=1`, the true regulator, a class-number
corridor, or any ordinary generation assumption. See `RESULT.md` for the
fatal index-orientation correction in the earlier draft.

Run the public standard-Python 3.12 replay, without `-O`:

```powershell
.\.venv\Scripts\python.exe -B research/elkies28-rank/checks/K28ActualClassNumber/FullUnitIndex/replay.py --short-output .scratch/NEW-BOUNDED-UNIT-BASE --gp "$env:TEMP/k28-native-pari2-88c4bcad346a/gp64-readline-2-18-1.exe" --output .scratch/NEW-BOUNDED-UNIT-VERIFY
```

Fresh base and private output directories are mandatory. The driver executes
native PARI 2.18.1's exact finite-place valuation code, generates fresh short
units/log bounds and old characters, performs new finite-field projective
certificate searches for p=31…151, and independently verifies all 36 cases.
Its exact last calculations verify `151 < HR/(2^20 L) < 152`, rounding
down to integer quotient 151. All 36 checks exclude index primes `p<=151`;
index 152 is irrelevant because it is not prime. The expression is an upper
bound on the ratio `(h/2^20)/I`, not on `I` itself.

The replay is only an **external** exact-arithmetic certificate of the bounded
conclusions; it does not construct concrete unit objects in Lean. No BNF class
oracle, GRH, `hrows`, `hpi`, ordinary surjection or class-number input is used.
`--public` is rejected because prior receipt files cannot replace fresh
production. Generated JSON/logs remain private and are not committed.
