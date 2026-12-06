import K28OrdinaryPresentation
import K28OrdinaryRankBridge

/- Expected failure, retained as a precise integration diagnostic:
LowerBoundLocal, already imported by the complete-family stack, declares
FractionalIdeal.toPrincipalIdeal_eq_one_iff before TauCeti's Operations module
attempts to declare the same global constant. -/
