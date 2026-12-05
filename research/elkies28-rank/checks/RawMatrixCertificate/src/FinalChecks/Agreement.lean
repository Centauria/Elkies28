import FinalChecks.Agreement.Group000
import FinalChecks.Agreement.Group001
import FinalChecks.Agreement.Group002
import FinalChecks.Agreement.Group003
import FinalChecks.Agreement.Group004
import FinalChecks.Agreement.Group005
import FinalChecks.Agreement.Group006
import FinalChecks.Agreement.Group007
import FinalChecks.Agreement.Group008
import FinalChecks.Agreement.Group009
import FinalChecks.Agreement.Group010
import FinalChecks.Agreement.Group011
import FinalChecks.Agreement.Group012
import FinalChecks.Agreement.Group013
import FinalChecks.Agreement.Group014
import FinalChecks.Agreement.Group015
import FinalChecks.Agreement.Group016
import FinalChecks.Agreement.Group017
import FinalChecks.Agreement.Group018
import FinalChecks.Agreement.Group019
import FinalChecks.Agreement.Group020
import FinalChecks.Agreement.Group021
import FinalChecks.Agreement.Group022
import FinalChecks.Agreement.Group023
import FinalChecks.Agreement.Group024
import FinalChecks.Agreement.Group025
import FinalChecks.Agreement.Group026
import FinalChecks.Agreement.Group027
import FinalChecks.Agreement.Group028
import FinalChecks.Agreement.Group029
import FinalChecks.Agreement.Group030
import FinalChecks.Agreement.Group031
import FinalChecks.Agreement.Group032
import FinalChecks.Agreement.Group033
import FinalChecks.Agreement.Group034
import FinalChecks.Agreement.Group035
import FinalChecks.Agreement.Group036
import FinalChecks.Agreement.Group037
import FinalChecks.Agreement.Group038
import FinalChecks.Agreement.Group039
import FinalChecks.Agreement.Group040
import FinalChecks.Agreement.Group041
import FinalChecks.Agreement.Group042
import FinalChecks.Agreement.Group043
import FinalChecks.Agreement.Group044
import FinalChecks.Agreement.Group045
import FinalChecks.Agreement.Group046
import FinalChecks.Agreement.Group047
import FinalChecks.Agreement.Group048
import FinalChecks.Agreement.Group049
import FinalChecks.Agreement.Group050
import FinalChecks.Agreement.Group051
import FinalChecks.Agreement.Group052
import FinalChecks.Agreement.Group053
import FinalChecks.Agreement.Group054
import FinalChecks.Agreement.Group055
import FinalChecks.Agreement.Group056
import FinalChecks.Agreement.Group057
import FinalChecks.Agreement.Group058
import FinalChecks.Agreement.Group059
import FinalChecks.Agreement.Group060
import FinalChecks.Agreement.Group061
import FinalChecks.Agreement.Group062
import FinalChecks.Agreement.Group063
import FinalChecks.Agreement.Group064
import FinalChecks.Agreement.Group065
import FinalChecks.Agreement.Group066
import FinalChecks.Agreement.Group067
import FinalChecks.Agreement.Group068
import FinalChecks.Agreement.Group069
import FinalChecks.Agreement.Group070
import FinalChecks.Agreement.Group071
import FinalChecks.Agreement.Group072
import FinalChecks.Agreement.Group073
import FinalChecks.Agreement.Group074
import FinalChecks.Agreement.Group075
import FinalChecks.Agreement.Group076
import FinalChecks.Agreement.Group077
import FinalChecks.Agreement.Group078
import FinalChecks.Agreement.Group079
import FinalChecks.Agreement.Group080
import FinalChecks.Agreement.Group081
import FinalChecks.Agreement.Group082
import FinalChecks.Agreement.Group083
import FinalChecks.Agreement.Group084
import FinalChecks.Agreement.Group085
import FinalChecks.Agreement.Group086

set_option maxRecDepth 16000
namespace Elkies28.FinalProof

theorem pivot_agreement_all : FlatLead.scan pivotAgreementCheck 0 83418 = true :=
  (FlatLead.scan_join (check := pivotAgreementCheck) (start := 0) (left := 41280) (right := 42138)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 0) (left := 20160) (right := 21120)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 0) (left := 9600) (right := 10560)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 0) (left := 4800) (right := 4800)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 0) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 0) (left := 960) (right := 960)
    agreementGroup000 agreementGroup001) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 1920) (left := 960) (right := 1920)
    agreementGroup002 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 2880) (left := 960) (right := 960)
    agreementGroup003 agreementGroup004))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 4800) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 4800) (left := 960) (right := 960)
    agreementGroup005 agreementGroup006) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 6720) (left := 960) (right := 1920)
    agreementGroup007 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 7680) (left := 960) (right := 960)
    agreementGroup008 agreementGroup009)))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9600) (left := 4800) (right := 5760)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9600) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 9600) (left := 960) (right := 960)
    agreementGroup010 agreementGroup011) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 11520) (left := 960) (right := 1920)
    agreementGroup012 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 12480) (left := 960) (right := 960)
    agreementGroup013 agreementGroup014))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14400) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 14400) (left := 960) (right := 1920)
    agreementGroup015 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 15360) (left := 960) (right := 960)
    agreementGroup016 agreementGroup017)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 17280) (left := 960) (right := 1920)
    agreementGroup018 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 18240) (left := 960) (right := 960)
    agreementGroup019 agreementGroup020))))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20160) (left := 10560) (right := 10560)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20160) (left := 4800) (right := 5760)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20160) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 20160) (left := 960) (right := 960)
    agreementGroup021 agreementGroup022) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 22080) (left := 960) (right := 1920)
    agreementGroup023 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 23040) (left := 960) (right := 960)
    agreementGroup024 agreementGroup025))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24960) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 24960) (left := 960) (right := 1920)
    agreementGroup026 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 25920) (left := 960) (right := 960)
    agreementGroup027 agreementGroup028)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 27840) (left := 960) (right := 1920)
    agreementGroup029 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 28800) (left := 960) (right := 960)
    agreementGroup030 agreementGroup031)))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30720) (left := 4800) (right := 5760)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30720) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 30720) (left := 960) (right := 960)
    agreementGroup032 agreementGroup033) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 32640) (left := 960) (right := 1920)
    agreementGroup034 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 33600) (left := 960) (right := 960)
    agreementGroup035 agreementGroup036))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 35520) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 35520) (left := 960) (right := 1920)
    agreementGroup037 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 36480) (left := 960) (right := 960)
    agreementGroup038 agreementGroup039)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 38400) (left := 960) (right := 1920)
    agreementGroup040 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 39360) (left := 960) (right := 960)
    agreementGroup041 agreementGroup042)))))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41280) (left := 21120) (right := 21018)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41280) (left := 10560) (right := 10560)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41280) (left := 4800) (right := 5760)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41280) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 41280) (left := 960) (right := 960)
    agreementGroup043 agreementGroup044) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 43200) (left := 960) (right := 1920)
    agreementGroup045 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 44160) (left := 960) (right := 960)
    agreementGroup046 agreementGroup047))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 46080) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 46080) (left := 960) (right := 1920)
    agreementGroup048 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 47040) (left := 960) (right := 960)
    agreementGroup049 agreementGroup050)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 48960) (left := 960) (right := 1920)
    agreementGroup051 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 49920) (left := 960) (right := 960)
    agreementGroup052 agreementGroup053)))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51840) (left := 4800) (right := 5760)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51840) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 51840) (left := 960) (right := 960)
    agreementGroup054 agreementGroup055) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 53760) (left := 960) (right := 1920)
    agreementGroup056 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 54720) (left := 960) (right := 960)
    agreementGroup057 agreementGroup058))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56640) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 56640) (left := 960) (right := 1920)
    agreementGroup059 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 57600) (left := 960) (right := 960)
    agreementGroup060 agreementGroup061)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 59520) (left := 960) (right := 1920)
    agreementGroup062 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 60480) (left := 960) (right := 960)
    agreementGroup063 agreementGroup064))))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62400) (left := 10560) (right := 10458)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62400) (left := 4800) (right := 5760)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62400) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 62400) (left := 960) (right := 960)
    agreementGroup065 agreementGroup066) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 64320) (left := 960) (right := 1920)
    agreementGroup067 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 65280) (left := 960) (right := 960)
    agreementGroup068 agreementGroup069))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 67200) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 67200) (left := 960) (right := 1920)
    agreementGroup070 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 68160) (left := 960) (right := 960)
    agreementGroup071 agreementGroup072)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 70080) (left := 960) (right := 1920)
    agreementGroup073 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 71040) (left := 960) (right := 960)
    agreementGroup074 agreementGroup075)))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72960) (left := 4800) (right := 5658)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72960) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 72960) (left := 960) (right := 960)
    agreementGroup076 agreementGroup077) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 74880) (left := 960) (right := 1920)
    agreementGroup078 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 75840) (left := 960) (right := 960)
    agreementGroup079 agreementGroup080))) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 77760) (left := 2880) (right := 2778)
    (FlatLead.scan_join (check := pivotAgreementCheck) (start := 77760) (left := 960) (right := 1920)
    agreementGroup081 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 78720) (left := 960) (right := 960)
    agreementGroup082 agreementGroup083)) (FlatLead.scan_join (check := pivotAgreementCheck) (start := 80640) (left := 960) (right := 1818)
    agreementGroup084 (FlatLead.scan_join (check := pivotAgreementCheck) (start := 81600) (left := 960) (right := 858)
    agreementGroup085 agreementGroup086)))))))

end Elkies28.FinalProof

#print axioms Elkies28.FinalProof.pivot_agreement_all
