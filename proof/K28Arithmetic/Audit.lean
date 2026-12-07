import K28Arithmetic
import K28Audit.All
import K28Audit.AxiomCheck

/-!
# Checks on retained local arithmetic components

The main audit remains independent in `K28Audit.All`. This separately pins
representative endpoints from the migrated local arithmetic components. They
are genuine K28 facts with their stated scope, not a proof of ordinary generation
or of the final rank target.
-/

open scoped BigOperators
open NumberField IsDedekindDomain

namespace K28Arithmetic.Audit

-- The complete 15,515 scalar CSR row relations.
assert_axioms_only Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows
#print sig Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows
#print axioms Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows

-- Exact right-kernel data on the actual retained full matrix, not integral Smith data.
assert_axioms_only Elkies28.K28TwoLocal.ker_eq_Nrange
assert_axioms_only Elkies28.K28TwoLocal.fullData_mul_retainedN_eq_two_mul_ANHalf
assert_axioms_only Elkies28.K28TwoLocal.minor_mul_inv_checked
#print sig Elkies28.K28TwoLocal.ker_eq_Nrange
#print sig Elkies28.K28TwoLocal.fullData_mul_retainedN_eq_two_mul_ANHalf
#print sig Elkies28.K28TwoLocal.minor_mul_inv_checked
#print axioms Elkies28.K28TwoLocal.ker_eq_Nrange
#print axioms Elkies28.K28TwoLocal.fullData_mul_retainedN_eq_two_mul_ANHalf
#print axioms Elkies28.K28TwoLocal.minor_mul_inv_checked

-- Bounded non-scalar valuation and finite-index tools, with all premises visible.
assert_axioms_only Elkies28.K28ValuationAtoms.rawPrincipalExponents_primeOfCert_eq_norm_factorization
assert_axioms_only Elkies28.K28ValuationAtoms.Row16.raw_valuation_eq_fullData
assert_axioms_only Elkies28.K28OddPrimaryFiniteIndex.ordinary_class_card_dvd_presented_card
#print sig Elkies28.K28ValuationAtoms.rawPrincipalExponents_primeOfCert_eq_norm_factorization
#print sig Elkies28.K28ValuationAtoms.Row16.raw_valuation_eq_fullData
#print sig Elkies28.K28OddPrimaryFiniteIndex.ordinary_class_card_dvd_presented_card
#print axioms Elkies28.K28ValuationAtoms.rawPrincipalExponents_primeOfCert_eq_norm_factorization
#print axioms Elkies28.K28ValuationAtoms.Row16.raw_valuation_eq_fullData
#print axioms Elkies28.K28OddPrimaryFiniteIndex.ordinary_class_card_dvd_presented_card

-- The pre-existing maximal-order matrix rank lower bound.
assert_axioms_only Elkies28.FinalProof.rank_ge_92618
#print sig Elkies28.FinalProof.rank_ge_92618
#print axioms Elkies28.FinalProof.rank_ge_92618

end K28Arithmetic.Audit
