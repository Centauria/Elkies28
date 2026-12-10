import K28SignedSparse

/-- Run with an exclusive, fresh destination path. The stream contains only
zero-based retained indices and the literal signed coefficients. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [name] =>
    let p : System.FilePath := name
    if ← p.pathExists then
      throw (IO.userError "signed export destination already exists")
    IO.FS.withFile p .write fun h => do
      h.putStrLn "149155 92638"
      for i in [:149155] do
        let es := Elkies28.K28SignedSparse.entries i
        let tokens := es.flatMap fun (j, v) => [toString j, toString v]
        h.putStrLn (String.intercalate " " (toString es.length :: tokens))
    pure 0
  | _ => throw (IO.userError "usage: ExportSigned DESTINATION")
