import FinalChecks.Pivot.Group000
import FinalChecks.Pivot.Group001
import FinalChecks.Pivot.Group002
import FinalChecks.Pivot.Group003
import FinalChecks.Pivot.Group004
import FinalChecks.Pivot.Group005
import FinalChecks.Pivot.Group006
import FinalChecks.Pivot.Group007
import FinalChecks.Pivot.Group008
import FinalChecks.Pivot.Group009
import FinalChecks.Pivot.Group010
import FinalChecks.Pivot.Group011
import FinalChecks.Pivot.Group012
import FinalChecks.Pivot.Group013
import FinalChecks.Pivot.Group014
import FinalChecks.Pivot.Group015
import FinalChecks.Pivot.Group016
import FinalChecks.Pivot.Group017
import FinalChecks.Pivot.Group018
import FinalChecks.Pivot.Group019
import FinalChecks.Pivot.Group020
import FinalChecks.Pivot.Group021
import FinalChecks.Pivot.Group022
import FinalChecks.Pivot.Group023
import FinalChecks.Pivot.Group024
import FinalChecks.Pivot.Group025
import FinalChecks.Pivot.Group026
import FinalChecks.Pivot.Group027
import FinalChecks.Pivot.Group028
import FinalChecks.Pivot.Group029
import FinalChecks.Pivot.Group030
import FinalChecks.Pivot.Group031
import FinalChecks.Pivot.Group032
import FinalChecks.Pivot.Group033
import FinalChecks.Pivot.Group034
import FinalChecks.Pivot.Group035
import FinalChecks.Pivot.Group036
import FinalChecks.Pivot.Group037
import FinalChecks.Pivot.Group038
import FinalChecks.Pivot.Group039
import FinalChecks.Pivot.Group040
import FinalChecks.Pivot.Group041
import FinalChecks.Pivot.Group042
import FinalChecks.Pivot.Group043
import FinalChecks.Pivot.Group044
import FinalChecks.Pivot.Group045
import FinalChecks.Pivot.Group046
import FinalChecks.Pivot.Group047
import FinalChecks.Pivot.Group048
import FinalChecks.Pivot.Group049
import FinalChecks.Pivot.Group050
import FinalChecks.Pivot.Group051
import FinalChecks.Pivot.Group052
import FinalChecks.Pivot.Group053
import FinalChecks.Pivot.Group054
import FinalChecks.Pivot.Group055
import FinalChecks.Pivot.Group056
import FinalChecks.Pivot.Group057
import FinalChecks.Pivot.Group058
import FinalChecks.Pivot.Group059
import FinalChecks.Pivot.Group060
import FinalChecks.Pivot.Group061
import FinalChecks.Pivot.Group062
import FinalChecks.Pivot.Group063
import FinalChecks.Pivot.Group064
import FinalChecks.Pivot.Group065
import FinalChecks.Pivot.Group066
import FinalChecks.Pivot.Group067
import FinalChecks.Pivot.Group068
import FinalChecks.Pivot.Group069
import FinalChecks.Pivot.Group070
import FinalChecks.Pivot.Group071
import FinalChecks.Pivot.Group072
import FinalChecks.Pivot.Group073
import FinalChecks.Pivot.Group074
import FinalChecks.Pivot.Group075
import FinalChecks.Pivot.Group076
import FinalChecks.Pivot.Group077
import FinalChecks.Pivot.Group078
import FinalChecks.Pivot.Group079
import FinalChecks.Pivot.Group080
import FinalChecks.Pivot.Group081
import FinalChecks.Pivot.Group082
import FinalChecks.Pivot.Group083
import FinalChecks.Pivot.Group084
import FinalChecks.Pivot.Group085
import FinalChecks.Pivot.Group086

set_option maxRecDepth 16000
namespace Elkies28.FinalProof

theorem pivots_all : FlatLead.scan pivotCheck 0 83418 = true :=
  (FlatLead.scan_join (check := pivotCheck) (start := 0) (left := 41280) (right := 42138)
    (FlatLead.scan_join (check := pivotCheck) (start := 0) (left := 20160) (right := 21120)
    (FlatLead.scan_join (check := pivotCheck) (start := 0) (left := 9600) (right := 10560)
    (FlatLead.scan_join (check := pivotCheck) (start := 0) (left := 4800) (right := 4800)
    (FlatLead.scan_join (check := pivotCheck) (start := 0) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 0) (left := 960) (right := 960)
    pivotGroup000 pivotGroup001) (FlatLead.scan_join (check := pivotCheck) (start := 1920) (left := 960) (right := 1920)
    pivotGroup002 (FlatLead.scan_join (check := pivotCheck) (start := 2880) (left := 960) (right := 960)
    pivotGroup003 pivotGroup004))) (FlatLead.scan_join (check := pivotCheck) (start := 4800) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 4800) (left := 960) (right := 960)
    pivotGroup005 pivotGroup006) (FlatLead.scan_join (check := pivotCheck) (start := 6720) (left := 960) (right := 1920)
    pivotGroup007 (FlatLead.scan_join (check := pivotCheck) (start := 7680) (left := 960) (right := 960)
    pivotGroup008 pivotGroup009)))) (FlatLead.scan_join (check := pivotCheck) (start := 9600) (left := 4800) (right := 5760)
    (FlatLead.scan_join (check := pivotCheck) (start := 9600) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 9600) (left := 960) (right := 960)
    pivotGroup010 pivotGroup011) (FlatLead.scan_join (check := pivotCheck) (start := 11520) (left := 960) (right := 1920)
    pivotGroup012 (FlatLead.scan_join (check := pivotCheck) (start := 12480) (left := 960) (right := 960)
    pivotGroup013 pivotGroup014))) (FlatLead.scan_join (check := pivotCheck) (start := 14400) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 14400) (left := 960) (right := 1920)
    pivotGroup015 (FlatLead.scan_join (check := pivotCheck) (start := 15360) (left := 960) (right := 960)
    pivotGroup016 pivotGroup017)) (FlatLead.scan_join (check := pivotCheck) (start := 17280) (left := 960) (right := 1920)
    pivotGroup018 (FlatLead.scan_join (check := pivotCheck) (start := 18240) (left := 960) (right := 960)
    pivotGroup019 pivotGroup020))))) (FlatLead.scan_join (check := pivotCheck) (start := 20160) (left := 10560) (right := 10560)
    (FlatLead.scan_join (check := pivotCheck) (start := 20160) (left := 4800) (right := 5760)
    (FlatLead.scan_join (check := pivotCheck) (start := 20160) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 20160) (left := 960) (right := 960)
    pivotGroup021 pivotGroup022) (FlatLead.scan_join (check := pivotCheck) (start := 22080) (left := 960) (right := 1920)
    pivotGroup023 (FlatLead.scan_join (check := pivotCheck) (start := 23040) (left := 960) (right := 960)
    pivotGroup024 pivotGroup025))) (FlatLead.scan_join (check := pivotCheck) (start := 24960) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 24960) (left := 960) (right := 1920)
    pivotGroup026 (FlatLead.scan_join (check := pivotCheck) (start := 25920) (left := 960) (right := 960)
    pivotGroup027 pivotGroup028)) (FlatLead.scan_join (check := pivotCheck) (start := 27840) (left := 960) (right := 1920)
    pivotGroup029 (FlatLead.scan_join (check := pivotCheck) (start := 28800) (left := 960) (right := 960)
    pivotGroup030 pivotGroup031)))) (FlatLead.scan_join (check := pivotCheck) (start := 30720) (left := 4800) (right := 5760)
    (FlatLead.scan_join (check := pivotCheck) (start := 30720) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 30720) (left := 960) (right := 960)
    pivotGroup032 pivotGroup033) (FlatLead.scan_join (check := pivotCheck) (start := 32640) (left := 960) (right := 1920)
    pivotGroup034 (FlatLead.scan_join (check := pivotCheck) (start := 33600) (left := 960) (right := 960)
    pivotGroup035 pivotGroup036))) (FlatLead.scan_join (check := pivotCheck) (start := 35520) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 35520) (left := 960) (right := 1920)
    pivotGroup037 (FlatLead.scan_join (check := pivotCheck) (start := 36480) (left := 960) (right := 960)
    pivotGroup038 pivotGroup039)) (FlatLead.scan_join (check := pivotCheck) (start := 38400) (left := 960) (right := 1920)
    pivotGroup040 (FlatLead.scan_join (check := pivotCheck) (start := 39360) (left := 960) (right := 960)
    pivotGroup041 pivotGroup042)))))) (FlatLead.scan_join (check := pivotCheck) (start := 41280) (left := 21120) (right := 21018)
    (FlatLead.scan_join (check := pivotCheck) (start := 41280) (left := 10560) (right := 10560)
    (FlatLead.scan_join (check := pivotCheck) (start := 41280) (left := 4800) (right := 5760)
    (FlatLead.scan_join (check := pivotCheck) (start := 41280) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 41280) (left := 960) (right := 960)
    pivotGroup043 pivotGroup044) (FlatLead.scan_join (check := pivotCheck) (start := 43200) (left := 960) (right := 1920)
    pivotGroup045 (FlatLead.scan_join (check := pivotCheck) (start := 44160) (left := 960) (right := 960)
    pivotGroup046 pivotGroup047))) (FlatLead.scan_join (check := pivotCheck) (start := 46080) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 46080) (left := 960) (right := 1920)
    pivotGroup048 (FlatLead.scan_join (check := pivotCheck) (start := 47040) (left := 960) (right := 960)
    pivotGroup049 pivotGroup050)) (FlatLead.scan_join (check := pivotCheck) (start := 48960) (left := 960) (right := 1920)
    pivotGroup051 (FlatLead.scan_join (check := pivotCheck) (start := 49920) (left := 960) (right := 960)
    pivotGroup052 pivotGroup053)))) (FlatLead.scan_join (check := pivotCheck) (start := 51840) (left := 4800) (right := 5760)
    (FlatLead.scan_join (check := pivotCheck) (start := 51840) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 51840) (left := 960) (right := 960)
    pivotGroup054 pivotGroup055) (FlatLead.scan_join (check := pivotCheck) (start := 53760) (left := 960) (right := 1920)
    pivotGroup056 (FlatLead.scan_join (check := pivotCheck) (start := 54720) (left := 960) (right := 960)
    pivotGroup057 pivotGroup058))) (FlatLead.scan_join (check := pivotCheck) (start := 56640) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 56640) (left := 960) (right := 1920)
    pivotGroup059 (FlatLead.scan_join (check := pivotCheck) (start := 57600) (left := 960) (right := 960)
    pivotGroup060 pivotGroup061)) (FlatLead.scan_join (check := pivotCheck) (start := 59520) (left := 960) (right := 1920)
    pivotGroup062 (FlatLead.scan_join (check := pivotCheck) (start := 60480) (left := 960) (right := 960)
    pivotGroup063 pivotGroup064))))) (FlatLead.scan_join (check := pivotCheck) (start := 62400) (left := 10560) (right := 10458)
    (FlatLead.scan_join (check := pivotCheck) (start := 62400) (left := 4800) (right := 5760)
    (FlatLead.scan_join (check := pivotCheck) (start := 62400) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 62400) (left := 960) (right := 960)
    pivotGroup065 pivotGroup066) (FlatLead.scan_join (check := pivotCheck) (start := 64320) (left := 960) (right := 1920)
    pivotGroup067 (FlatLead.scan_join (check := pivotCheck) (start := 65280) (left := 960) (right := 960)
    pivotGroup068 pivotGroup069))) (FlatLead.scan_join (check := pivotCheck) (start := 67200) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 67200) (left := 960) (right := 1920)
    pivotGroup070 (FlatLead.scan_join (check := pivotCheck) (start := 68160) (left := 960) (right := 960)
    pivotGroup071 pivotGroup072)) (FlatLead.scan_join (check := pivotCheck) (start := 70080) (left := 960) (right := 1920)
    pivotGroup073 (FlatLead.scan_join (check := pivotCheck) (start := 71040) (left := 960) (right := 960)
    pivotGroup074 pivotGroup075)))) (FlatLead.scan_join (check := pivotCheck) (start := 72960) (left := 4800) (right := 5658)
    (FlatLead.scan_join (check := pivotCheck) (start := 72960) (left := 1920) (right := 2880)
    (FlatLead.scan_join (check := pivotCheck) (start := 72960) (left := 960) (right := 960)
    pivotGroup076 pivotGroup077) (FlatLead.scan_join (check := pivotCheck) (start := 74880) (left := 960) (right := 1920)
    pivotGroup078 (FlatLead.scan_join (check := pivotCheck) (start := 75840) (left := 960) (right := 960)
    pivotGroup079 pivotGroup080))) (FlatLead.scan_join (check := pivotCheck) (start := 77760) (left := 2880) (right := 2778)
    (FlatLead.scan_join (check := pivotCheck) (start := 77760) (left := 960) (right := 1920)
    pivotGroup081 (FlatLead.scan_join (check := pivotCheck) (start := 78720) (left := 960) (right := 960)
    pivotGroup082 pivotGroup083)) (FlatLead.scan_join (check := pivotCheck) (start := 80640) (left := 960) (right := 1818)
    pivotGroup084 (FlatLead.scan_join (check := pivotCheck) (start := 81600) (left := 960) (right := 858)
    pivotGroup085 pivotGroup086)))))))

end Elkies28.FinalProof

#print axioms Elkies28.FinalProof.pivots_all
