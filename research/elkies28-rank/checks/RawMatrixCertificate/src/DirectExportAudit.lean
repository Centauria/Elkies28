import DirectFinalProof

-- Both the definition and exact type are printed in the reproduction log.
#check (FullData.A : Matrix (Fin 149155) (Fin 92638) ℤ)
#print FullData.A
#check (Elkies28.FinalProof.rank_ge_92618 :
  92618 ≤ (FullData.A.map (Int.castRingHom (ZMod 2))).rank)

#print axioms Elkies28.FinalProof.rank_ge_92618
#print axioms Elkies28.FinalProof.rank_ge_of_checked_direct
#print axioms Elkies28.FinalProof.partition_all
#print axioms Elkies28.FinalProof.pivot_agreement_all
#print axioms Elkies28.FinalProof.pivots_all
#print axioms Elkies28.FinalProof.residuals_all
#print axioms Elkies28.FinalProof.circuit_pivots_all
#print axioms Elkies28.FinalProof.circuit_residuals_all
#print axioms Elkies28.FinalProof.circuit_of_scans
#print axioms Elkies28.FinalProof.observation_verified
#print axioms Elkies28.FinalProof.r_size_verified
#print axioms Elkies28.FinalProof.p_size_verified
#print axioms Elkies28.FinalProof.pade_verified
#print axioms Elkies28.FinalProof.bezout_verified
#print axioms Elkies28.QuotientCircuit.rank_ge_of_circuit_bits_key
#print axioms Elkies28.QuotientCircuit.circuitOK_sound_packed
#print axioms KrylovCert.shifted_linearIndependent_of_pade
#print axioms FullData.keep_injective
#print axioms FullData.inv_keep
