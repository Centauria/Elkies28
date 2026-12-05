/- Metadata-only Lean-4.36 compatibility layer for replaying the untouched
`FormalConjectures/Wikipedia/EllipticCurveRank.lean` source. This is not the
upstream FormalConjecturesUtil library and records no mathematical statement.
The three attribute parsers match exactly the forms used by that source. Their
handlers intentionally discard metadata; they do not alter declarations, simp
sets, instances, tactics, proof obligations, or axioms. -/
module

public import Mathlib

public meta section

register_option linter.style.formal_proof_palomar : Bool := {
  defValue := true
  descr := "accepted for source compatibility; no-op metadata compatibility layer"
}

syntax formalProofKind := &"formal_conjectures" <|> &"lean4" <|> &"other_system"
syntax problemStatus := &"open" <|> &"solved"
syntax CategorySyntax := &"textbook"
    <|> (&"research" problemStatus) <|> &"test" <|> &"API"
syntax subjectList := many(num)

syntax (name := Category_attr) "category" CategorySyntax : attr
syntax (name := problemSubject) "AMS" subjectList : attr
syntax (name := FormalProof_attr) (&"conditional ")? "formal_proof" &"using" formalProofKind
  &"at" str (&"assuming" ident+)? : attr

initialize Lean.registerBuiltinAttribute {
  name := `Category_attr
  descr := "no-op compatibility parser for FormalConjectures category metadata"
  add := fun _decl _stx _attrKind => pure ()
  applicationTime := .afterTypeChecking
}

initialize Lean.registerBuiltinAttribute {
  name := `problemSubject
  descr := "no-op compatibility parser for FormalConjectures AMS metadata"
  add := fun _decl _stx _attrKind => pure ()
  applicationTime := .afterTypeChecking
}

initialize Lean.registerBuiltinAttribute {
  name := `FormalProof_attr
  descr := "no-op compatibility parser for FormalConjectures formal-proof metadata"
  add := fun _decl _stx _attrKind => pure ()
  applicationTime := .afterTypeChecking
}
