# Checked scoped ERH-application interfaces (smx4g9qm5)

**Status: all four scoped directions checked and accepted. Root Elkies28 is
still NOT YET. No general-ERH completion, no unconditional g_S≤13, and no
standard-axiom-only exact rank theorem follow from these receipts alone.**

The source publication commit is still `c578e9b1...`; upstream Lean 4.36 was
not rebuilt. Brumer–Stark and Colmez are published/preprint theorems but stay
external axioms there. The ordinary class bound `g≤20` is not the specialized
small-localization bound `g_S0≤15`.

## Accepted scopes and actual checks

1. **Reflection:** [report](ERHAudit.md),
   [Lean certificate](sources/CriticalStripCertificate.lean),
   [replay](CriticalStrip.replay.log).
   The main statement proves open-critical-strip RH from right-half-plane
   nonvanishing, the meromorphic continuation identity `P=(s−1)Z`, and a
   functional equation for that same Z. It discharges the exact gamma and
   discriminant factors; it does not globally identify the raw LSeries with
   a meromorphic continuation. Those analytic bridges remain explicit.
2. **Averaged Colmez:** [source/application audit](averaged-colmez-application.md).
   The final endpoint does not need a second marked-height axiom. Its actual
   inputs are `hAvg` and the separately produced Brumer–Stark input. Source
   formulae, the hAvg-to-stage-height identity, and its nonzero-place-count
   cancellation were checked directly. This does not reprove Yuan–Zhang.
3. **Brumer–Stark:** [certificate](brumer-stark-application-certificate.md).
   Both retained primary PDF texts and hashes were read, including the full
   contragredient Q/Z dual, minus ring, and sharp Stickelberger element. The
   principal normalization sign at 0 is multiplied by the proved zero
   dyadic-depleted reading. No full local upstream build or literature proof
   is claimed.
4. **BDF/KSW/localization:** [audit](LocalizedAudit.md),
   [general helper](sources/ERHGenerationApplication.lean),
   [literal class-group interface](sources/LocalizedThirteenInterface.lean),
   [consumer](sources/Consumer.lean), [fresh build](LocalizedThirteen.replay.log).
   The theorem `classTorsionRank2_le_thirteen_of_localization_certificate`
   really concludes `classTorsionRank2 B ≤ 13`, assuming surjectivity, exact
   kernel `W`, finrank W=2 and rank A≤15. It does not fabricate those inputs.

The coordinator serially rebuilt the two new Lean interfaces and consumer;
all principal axiom lists are only `propext`, `Classical.choice`,
`Quot.sound`. No `sorry`, `admit`, added `axiom`, `opaque`, or
`native_decide` is present. Earlier missing-file submissions were rejected
until full persistent artifact paths and original files were supplied.

## Combined finite downstream evidence

The [BDF/retained-column combined receipt](../TotallyRealBDF/README.md)
contains the actual interval replay and full factor-base cross-check.
At T=200440 the interval margin is positive; all 18103 noninertial small
prime ideals reduce to degree-one classes in the retained matrix and all 307
mod-2 empty deleted columns exceed the threshold. The current folder also
retains convenience copies of its two replay logs and receipt description.

Assuming the complete Axiom report and its three external literature
specializations, this gives the coherent mathematical chain `ERH → BDF/mod-two
generation`. The original external full matrix gives ordinary g≤20; it is a
separate intermediate, not the number 15. The small-localized factor base and
its distinct external rank certificate 92606 in 92621 columns, together with
localization hkill, give g_S0≤15. Exact W-kernel quotient with dim W=2 then
gives g_S≤13. The last rank step is the separately checked PrimeAbove26/
RealSignClosure chain. Those external finite inputs must not be compressed as
though ERH+BDF alone supplied the numbers. The Hasse–Weil analytic-rank route
is not used here.

What remains is precisely substantive: supply unconditional mathematical
proof of genuine T.integer g_S≤13, discharge the external analytical inputs
and reflection in Lean, and import the finite field/BDF/matrix/Kummer data
into the normalized T.integer objects without extra axioms. Nothing here is
a substitute for that work. There is no new `OMA.solution` for the exact
rank equality in this audit.

## Subsequent partial review, explicitly not an accepted solution

The final `smx4h0ntw` review ended exhausted with no accepted solution. One
member produced no findings; the other left the useful but partial
[formal layer review](FormalLayerReview.md) and
[recompile description](FormalLayerRecompile.log). Their cited deficits were
checked individually, not treated as a wholesale rejection of the finite
arithmetic or as a successful complete review. The conditional report now
disambiguates the lower-bound `OMA.solution` from the exact equality, cites
the literal 17-column producer and the external GP residue-degree replay,
and explicitly keeps the ordinary 20 / small-localized 15 distinction.

The previously missing abstract linear-algebra module is now at
`checks/ClassCharacterDimTwo/ClassCharacterDimTwo.lean`, with its new
[rebuild log](checks/ClassCharacterDimTwo/ClassCharacterDimTwo.log): both
`110`-style character-independence and `dim W=2` axioms are standard only.
This is not the missing number-field import of the character values.
Older `≤12` documentation is marked historically superseded by the completed
real-sign functional, rather than used as a live conditional theorem.

All report material remains local under the user's current publication hold;
no note, public branch, or pull request for this package was submitted.
