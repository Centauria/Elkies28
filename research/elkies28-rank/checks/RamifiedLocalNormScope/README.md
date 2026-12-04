# Exact span dimension if three big ramified classes are nonzero, and a local-norm no-go

**Status: an abstract exact F2 theorem and a local norm obstruction no-go.
No actual three class nonvanishing, `dim span=2` or rank/dimension claim for the
actual Elkies class quotient.**

## F2 dimension theorem

`finrank_span_triple_eq_two` proves on an arbitrary F2-module:

if x+y+z=0 and x,y,z are all nonzero, then span{x,y,z} has dimension exactly 2.

To show the pair is independent, if 0•y=x then x=0 (excluded), and if y=x then
x+x+z=0 forces z=0 (excluded by characteristic two where x+x=0).  Finally z=x+y,
so the known `finrank_span_eq_card` setter applies.  No extra pairwise ordering,
non-equality axioms or three-way independence are required.

For actual ramified images rho1,rho2,rho3 in localized Cl/2, the earlier
independently checked derivative relation gives their sum zero.  But this file
still needs to prove each rho_i is nonzero.  Such nonvanishing has not been
provided, and plain non-principality is already insufficient without also
checking whether the class becomes square (trivial) modulo 2 or in localized
S-integers.  The possibility span=0 or 1 is still open, so there is no gS=13
inference from this generic theorem alone.

## Local norm obstruction is absent everywhere

The additional local analysis asks whether an element α generating the big
ramified prime r must satisfy N(α)=±p (necessary because the ideal is degree 1)
and whether it can be eliminated at some prime q.  It cannot.

* For unramified finite q, integral p-units in a local component are captured by
  unramified norm via residual norm and first-unit trace lift.
* At every other ramified discriminant prime there is an e=f=1 completion, not
  merely residual degree one, so p itself is integral in that component while
  one still obtains norm±p by setting all others to 1.
* At q=mega_p itself, decompose as r^2*u.  For a uniformizer π of the ramified
  quadratic component, Norm π=p*c.  Put c^{-1} in the split component Q_p to
  normalize total norm p (times -1 gives -p), with integrality intact.
* Every cubic extension has a real embedding; put ±p there, with 1 in the other
  components.

Consequently local norm congruence cannot obstruct the necessary relation
N(α)=±p.  This is an accurate no-go against using those equations to establish
non-principality.  It is not proof that r is principal, or nonprincipal, or
nonzero in a square quotient.  The no-go stays local; bilinear global square/ray
class arguments are separate.

## Integer versus field data actually certified in Lean

The `.lean` verifies big0 primality, the remaining Lucas-prime inputs, exact
`K28Cubic.Dfield` integer factorization, and that every prime divisor appears in
the specified list.  These are real plain Lean arithmetic results and all five
axiom reports use only the standard three.

It explicitly does **not** identify `Dfield` with the Lean field discriminant or
formalize split3's ideal factors.  `verify_local_norm_scope.py` authenticates
the retained split3 stdout and checks every ramified prime has an e=f=1 factor
and the three big targets have degree-one pairs with e=(2,1).  The parser
preserves the external scope and does not compute or import that decomposition
as a kernel theorem.

Rebuilds in `reproduce.new.log` and original sourced reports were successful.
The primary artifact is `formal/RamifiedLocalNormScope.lean`, with
`RamifiedLocalNormScope.md`, executable `reproduce.sh`, checker Python and
output hashes kept here.

Current first, middle and last unclosed inputs are precisely class nonvanishing
of the actual rho_20650099, rho_P1 and rho_P2 respectively, either via ray-
class characters or another nonvanishing certificate.  A global square-class
argument is not substituted by N(α)=±p in a local field.
