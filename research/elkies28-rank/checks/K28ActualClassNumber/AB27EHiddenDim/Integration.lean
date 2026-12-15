import RouteE.OAIERH
import K28HiddenDimension

/-! Cross-branch integration check for E's unconditional mod-two generation.

This file is deliberately NOT listed in `lakefile.toml`: it imports the
`RouteE.OAIERH` module from the E workspace, which is not yet part of this
repository's public dependency closure.  It is compiled with a LEAN_PATH that
contains the E workspace's `.lake/build/lib/lean` plus a scratch overlay
holding freshly compiled copies of the A-side `K28HiddenCharacterBasis` and
`K28HiddenDimension` modules.  See `RESULT.md` for the exact recipe. -/

open Elkies28

-- E's cross-branch unconditional mod-two generation theorem.
#print sig Elkies28.RouteE.hgen_routeE_unconditional
#print axioms Elkies28.RouteE.hgen_routeE_unconditional

/-- Unconditional vanishing of the hidden-character dimension, obtained by
combining E's unconditional mod-two generation with the A-side dimension
identity and `hiddenDim_eq_zero_of_surjective`. -/
theorem k28_hiddenDim_eq_zero_unconditional :
    Elkies28.K28HiddenCharacterBasis.hiddenDim = 0 :=
  Elkies28.K28HiddenDimension.hiddenDim_eq_zero_of_surjective
    Elkies28.RouteE.hgen_routeE_unconditional

#print sig k28_hiddenDim_eq_zero_unconditional
#print axioms k28_hiddenDim_eq_zero_unconditional
assert_axioms_only k28_hiddenDim_eq_zero_unconditional
