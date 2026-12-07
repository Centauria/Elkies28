import K28BDFUnconditionalObstruction

open scoped NumberField BigOperators

namespace Elkies28.K28BDFUnconditionalObstruction

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Literal retained-cutoff instance: BDF Corollary 5.2's numerical hypothesis
is false. This says nothing against generation by another method. -/
theorem k28_bdfUncond_criterion_fails_200440 :
    bdfUncondS K28Cubic.K 200440 < bdfUncondD K28Cubic.K := by
  exact k28_bdfUncond_criterion_fails (T := 200440) (by norm_num) (by norm_num)

#print sig k28_bdfUncond_criterion_fails_200440
#print axioms k28_bdfUncond_criterion_fails_200440

end Elkies28.K28BDFUnconditionalObstruction
