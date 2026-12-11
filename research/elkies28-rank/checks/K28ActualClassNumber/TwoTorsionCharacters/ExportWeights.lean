import K28ActualModFourMath

/-- Export the existing literal_rows, without introducing a new semantic object.
Each data row is: zero_based_raw_relation_index W[0,i] ... W[19,i].
The integer entries are computed by the same intLane used by literalWeights. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [name] =>
    let p : System.FilePath := name
    if ← p.pathExists then
      throw (IO.userError "literal-weight destination already exists")
    IO.FS.withFile p .write fun h => do
      h.putStrLn "K28_LITERAL_WEIGHTS_V1 20 149155"
      h.putStrLn ("# rawDrops " ++ toString Elkies28.K28FourData.rawDrops)
      for i in [:149155] do
        let mask := Elkies28.K28FourData.weights i
        let values := (List.range 20).map fun t =>
          toString (Elkies28.K28ModFourInput.intLane mask t)
        h.putStrLn (String.intercalate " " (toString i :: values))
      h.putStrLn ("# checked theorem Elkies28.K28ActualModFourMath.literal_checked")
    pure 0
  | _ => throw (IO.userError "usage: ExportWeights DESTINATION")

#print axioms Elkies28.K28ActualModFourMath.literal_checked
#print axioms Elkies28.K28FourData.literal_product
