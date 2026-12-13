import K28PrimitiveIntSupport
import K28Audit.AxiomCheck

namespace Elkies28.K28PrimitiveIntSupport

#print sig support_complete
#print sig columnSum_eq_full
#print sig columnZero_eq_full
#print sig rawProject_sound
#print sig row_support_eq
#print sig block_columnOK
#print sig bounded_matrix_relation
#print sig full_selected_column_relation
#print sig selectedLiteral_ne_rowFour

#print axioms support_complete
#print axioms columnSum_eq_full
#print axioms columnZero_eq_full
#print axioms rawProject_sound
#print axioms row_support_eq
#print axioms block_columnOK
#print axioms bounded_matrix_relation
#print axioms full_selected_column_relation
#print axioms selectedLiteral_ne_rowFour

assert_axioms_only support_complete columnSum_eq_full columnZero_eq_full rawProject_sound
  row_support_eq block_columnOK bounded_matrix_relation full_selected_column_relation
  selectedLiteral_ne_rowFour

end Elkies28.K28PrimitiveIntSupport
