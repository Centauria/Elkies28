import RouteE.FinalAssembly
import K28Audit.AxiomCheck

/-!
# Route E final assembly independent audit sheet

Compiled after `proof/RouteE/FinalAssembly.lean` using the line1 non-scalar
olean environment:

  $env:LEAN_PATH = 'D:\Spaces\Lean\Elkies28-line1\.lake\build\lib\lean'
  lake env lean research/elkies28-rank/generation/route-e/FinalAssembly_check.lean

It prints the exact statement and kernel axiom set of the terminal theorem
`Elkies28.RouteE.rank_elkies28` and of the row-relation bridge.
-/

open NumberField IsDedekindDomain
open scoped NumberField

#print sig Elkies28.RouteE.ordinaryPiOn_0_133640
#print axioms Elkies28.RouteE.ordinaryPiOn_0_133640

#print sig Elkies28.RouteE.ordinaryRows_all
#print axioms Elkies28.RouteE.ordinaryRows_all

#print sig Elkies28.RouteE.rank_elkies28
#print axioms Elkies28.RouteE.rank_elkies28

#check (Elkies28.RouteE.rank_elkies28 :
  Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28)

assert_axioms_only Elkies28.RouteE.ordinaryPiOn_0_133640
assert_axioms_only Elkies28.RouteE.ordinaryRows_all
assert_axioms_only Elkies28.RouteE.rank_elkies28
