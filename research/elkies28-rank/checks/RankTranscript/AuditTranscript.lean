import PayloadTranscript

open Elkies28.Transcript Elkies28.PayloadTranscript

namespace Elkies28.PayloadTranscript.Audit

/-- A literal matrix carrying exactly those 128 audited CSR rows. -/
def M : Matrix (Fin 128) (Fin 92638) (ZMod 2) :=
  fun i => maskVec 92638 (pmaskV i)

example : 128 ≤ M.rank :=
  payload_rank_ge 128 M id (fun _ => rfl)

#print axioms Elkies28.PayloadTranscript.Audit.M
#print axioms Elkies28.Transcript.rank_ge_of_transcript
#print axioms Elkies28.Transcript.testBit_two_pow_sub_one
#print axioms Elkies28.Transcript.testBit_eq_false_of_land_eq_zero
#print axioms Elkies28.Transcript.maskVec_add
#print axioms Elkies28.Transcript.maskVec_foldl
#print axioms Elkies28.Transcript.sum_mem_of_forall_mem
#print axioms Elkies28.PayloadTranscript.hprev
#print axioms Elkies28.PayloadTranscript.heq
#print axioms Elkies28.PayloadTranscript.hlead0
#print axioms Elkies28.PayloadTranscript.hlead1
#print axioms Elkies28.PayloadTranscript.hlt
#print axioms Elkies28.PayloadTranscript.hinj
#print axioms Elkies28.PayloadTranscript.payload_rank_ge
#print axioms Elkies28.RankCert2.rank_ge_of_witness_cert
#print axioms Elkies28.RankCert2.rank_ge_of_row_cert
#print axioms Elkies28.RankCert2.row_lead_format_capped
#print axioms Elkies28.RankCert2.rank_ge_two_of_combined_witness

end Elkies28.PayloadTranscript.Audit
