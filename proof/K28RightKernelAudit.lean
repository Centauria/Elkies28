import K28RightKernelBounds
import K28TwoLocalRetained
import K28TwoLocalData

/- Independent expanded-signature and axiom audit for the retained 2-local components. -/
namespace Elkies28.K28TwoLocal

example : LinearMap.ker Amod.mulVecLin = LinearMap.range Nmod.mulVecLin := ker_eq_Nrange
example : FullData.A * retainedN = (2 : ℤ) • ANHalf := fullData_mul_retainedN_eq_two_mul_ANHalf
example : minor * minorInv = 1 := minor_mul_inv_checked

#print sig ker_eq_Nrange
#print sig fullData_mul_retainedN_eq_two_mul_ANHalf
#print sig fullData_AN_entry_even
#print sig fullData_AN_entry_eq_two_mul_half
#print sig rawDot_eq_fullData_row_dot
#print sig Amod_mul_Nmod_eq_zero
#print sig Nmod_mulVec_injective
#print sig free_minor_mod
#print sig minor_mul_inv_checked
#print sig allEven_rawOdd
#print sig allRowOK
#print sig allowed_of_kernelBit

#print axioms ker_eq_Nrange
#print axioms fullData_mul_retainedN_eq_two_mul_ANHalf
#print axioms fullData_AN_entry_even
#print axioms fullData_AN_entry_eq_two_mul_half
#print axioms rawDot_eq_fullData_row_dot
#print axioms Amod_mul_Nmod_eq_zero
#print axioms Nmod_mulVec_injective
#print axioms free_minor_mod
#print axioms minor_mul_inv_checked
#print axioms allEven_rawOdd
#print axioms allRowOK
#print axioms allowed_of_kernelBit

end Elkies28.K28TwoLocal
