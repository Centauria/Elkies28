import K28FourData.Weights

/-! Export the actual checked weights for the independent integer verifier.
Selector indices are converted from raw to retained coordinates. -/

open Elkies28.K28FourData

def main : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn "K28MOD4 1 149155 92638 20"
  out.putStrLn (String.intercalate " " (rawDrops.map fun c => toString (FullData.invCode c)))
  for i in [:149155] do
    let (lo, hi) := weights i
    out.putStrLn s!"{lo} {hi}"
