import DirectChecks
import FinalChecks
import FinalScalars

/-! Exact rank lower bound for the signed, projected integer CSR. Each closed
premise below is traced to the original packed signed row and/or a finite
kernel-checked packet computation. -/

namespace Elkies28.FinalProof

/-- The mod-two rank of the actual projected integer matrix is at least 92,618. -/
theorem rank_ge_92618 : 92618 ≤ (FullData.A.map (Int.castRingHom (ZMod 2))).rank :=
  rank_ge_of_checked_direct ⟨partition_all, pivots_all, residuals_all⟩
    PivotPackets.lookup KrylovData.x uCols
    KrylovData.rBits KrylovData.pBits KrylovData.bezoutRBits KrylovData.bezoutPBits
    uCols_valid r_size_verified p_size_verified pade_verified bezout_verified
    (circuit_of_scans circuit_pivots_all circuit_residuals_all)

end Elkies28.FinalProof

#print axioms Elkies28.FinalProof.rank_ge_92618
