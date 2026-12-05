import K28IndexField

open Polynomial NumberField
open Elkies28.K28IndexCertificate

set_option pp.universes true in
set_option pp.explicit true in
#check @Elkies28.K28IndexCertificate.theta

set_option pp.universes true in
set_option pp.explicit true in
#check @Elkies28.K28IndexCertificate.thetaIndex

set_option pp.universes true in
set_option pp.explicit true in
#check @Elkies28.K28IndexCertificate.discr_eq_fieldDiscr_mul_thetaIndex_sq

set_option pp.universes true in
set_option pp.explicit true in
#check @Elkies28.K28IndexCertificate.mem_indexPrimeCandidates_of_prime_dvd_thetaIndex

set_option pp.universes true in
set_option pp.explicit true in
#check @Elkies28.K28IndexCertificate.mem_indexPrimeCandidates_of_prime_dvd_exponent

#print Elkies28.K28IndexCertificate.theta
#print Elkies28.K28IndexCertificate.thetaIndex
#print axioms Elkies28.K28IndexCertificate.discr_eq_fieldDiscr_mul_thetaIndex_sq
#print axioms Elkies28.K28IndexCertificate.mem_indexPrimeCandidates_of_prime_dvd_thetaIndex
#print axioms Elkies28.K28IndexCertificate.mem_indexPrimeCandidates_of_prime_dvd_exponent
