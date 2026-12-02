import OneRealPlaceReindex
import DyadicMinusMultipleOrbitDeletion

set_option pp.universes true in
set_option pp.explicit true in
set_option pp.fullNames true in
#check @DKSW.OneRealPlace.localGlobalNablaReindexEquiv

set_option pp.universes true in
set_option pp.explicit true in
set_option pp.fullNames true in
#check @DKSW.OneRealPlace.oneRealResidualNablaEquiv

set_option pp.universes true in
set_option pp.explicit true in
set_option pp.fullNames true in
#check @DKSW.OneRealPlace.fitt_baseChange_oneRealNative_eq_fitt_oneRealFundamental

set_option pp.universes true in
set_option pp.explicit true in
set_option pp.fullNames true in
#check @DKSW.SelmerDeletion.fitt_baseChange_initialSel_eq_terminalSel_mul_span_inverseEulerProd

set_option pp.universes true in
set_option pp.explicit true in
set_option pp.fullNames true in
#check @DKSW.SelmerDeletion.exists_mem_fitt_baseChange_terminalSel_of_mem_fitt_initialSel

set_option pp.universes true in
set_option pp.explicit true in
set_option pp.fullNames true in
#check @DKSW.SelmerDeletion.exists_mem_fitt_dyadicMinus_terminalSel_of_algebraMap_mem_fitt_initialSel

#print axioms DKSW.OneRealPlace.localGlobalNablaReindexEquiv
#print axioms DKSW.OneRealPlace.oneRealOrbit_unique
#print axioms DKSW.OneRealPlace.oneRealIndexEquiv
#print axioms DKSW.OneRealPlace.markedArchPlace_oneRealOrbit
#print axioms DKSW.OneRealPlace.range_localizedResidualCoefficient_ray
#print axioms DKSW.OneRealPlace.oneRealResidualNablaEquiv
#print axioms DKSW.OneRealPlace.fitt_oneRealNative_eq_fitt_oneRealFundamental
#print axioms DKSW.OneRealPlace.fitt_baseChange_oneRealNative_eq_fitt_oneRealFundamental

#print axioms DKSW.SelmerDeletion.span_prod_sub_one_eq_span_prod_one_sub_inv
#print axioms DKSW.SelmerDeletion.fitt_baseChange_initialSel_eq_terminalSel_mul_span_inverseEulerProd
#print axioms DKSW.SelmerDeletion.exists_mem_fitt_baseChange_terminalSel_of_mem_fitt_initialSel
#print axioms DKSW.SelmerDeletion.exists_mem_fitt_dyadicMinus_terminalSel_of_algebraMap_mem_fitt_initialSel
