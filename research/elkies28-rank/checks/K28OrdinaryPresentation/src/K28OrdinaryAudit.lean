import K28OrdinaryPresentation
import K28RawColumns59
import K28ScalarFortyOne

open IsDedekindDomain
open Elkies28.K28OrdinaryPresentation

namespace Elkies28.K28OrdinaryAudit

#print sig Elkies28.K28OrdinaryPresentation.rawData_rawColumns

/-- Independent agreement with the accepted 41-prime assignment `r17 -> v32`. -/
theorem ordinaryClass_17 : ordinaryClass ⟨17, by decide⟩ =
    Additive.ofMul Elkies28.K28ScalarRelations.v32.classGroupMk := by rfl

/-- Independent agreement with the accepted 41-prime assignment `r19 -> v0`. -/
theorem ordinaryClass_18 : ordinaryClass ⟨18, by decide⟩ =
    Additive.ofMul Elkies28.K28ScalarRelations.v0.classGroupMk := by rfl

/-- Independent agreement with the accepted 41-prime assignment `r21 -> v9`. -/
theorem ordinaryClass_19 : ordinaryClass ⟨19, by decide⟩ =
    Additive.ofMul Elkies28.K28ScalarRelations.v9.classGroupMk := by rfl

/-- Independent agreement with the accepted 59-prime assignment for `r22`. -/
theorem ordinaryClass_22 : ordinaryClass ⟨22, by decide⟩ =
    Additive.ofMul Elkies28.K28RawColumns59.v22.classGroupMk := by rfl

/-- Independent agreement with the accepted 59-prime assignment for `r42`. -/
theorem ordinaryClass_23 : ordinaryClass ⟨23, by decide⟩ =
    Additive.ofMul Elkies28.K28RawColumns59.v42.classGroupMk := by rfl

/-- Independent agreement with the accepted 59-prime assignment for `r58`. -/
theorem ordinaryClass_24 : ordinaryClass ⟨24, by decide⟩ =
    Additive.ofMul Elkies28.K28RawColumns59.v58.classGroupMk := by rfl

#print axioms Elkies28.K28OrdinaryPresentation.rawData_rawColumns
#print axioms Elkies28.K28OrdinaryAudit.ordinaryClass_17
#print axioms Elkies28.K28OrdinaryAudit.ordinaryClass_18
#print axioms Elkies28.K28OrdinaryAudit.ordinaryClass_19
#print axioms Elkies28.K28OrdinaryAudit.ordinaryClass_22
#print axioms Elkies28.K28OrdinaryAudit.ordinaryClass_23
#print axioms Elkies28.K28OrdinaryAudit.ordinaryClass_24

end Elkies28.K28OrdinaryAudit
