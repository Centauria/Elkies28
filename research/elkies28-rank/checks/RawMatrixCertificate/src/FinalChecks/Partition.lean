import FinalChecks.Partition.Group000
import FinalChecks.Partition.Group001
import FinalChecks.Partition.Group002
import FinalChecks.Partition.Group003
import FinalChecks.Partition.Group004
import FinalChecks.Partition.Group005
import FinalChecks.Partition.Group006
import FinalChecks.Partition.Group007
import FinalChecks.Partition.Group008
import FinalChecks.Partition.Group009
import FinalChecks.Partition.Group010
import FinalChecks.Partition.Group011
import FinalChecks.Partition.Group012
import FinalChecks.Partition.Group013
import FinalChecks.Partition.Group014
import FinalChecks.Partition.Group015
import FinalChecks.Partition.Group016
import FinalChecks.Partition.Group017
import FinalChecks.Partition.Group018
import FinalChecks.Partition.Group019
import FinalChecks.Partition.Group020
import FinalChecks.Partition.Group021
import FinalChecks.Partition.Group022
import FinalChecks.Partition.Group023
import FinalChecks.Partition.Group024
import FinalChecks.Partition.Group025
import FinalChecks.Partition.Group026
import FinalChecks.Partition.Group027
import FinalChecks.Partition.Group028
import FinalChecks.Partition.Group029
import FinalChecks.Partition.Group030
import FinalChecks.Partition.Group031
import FinalChecks.Partition.Group032
import FinalChecks.Partition.Group033
import FinalChecks.Partition.Group034
import FinalChecks.Partition.Group035
import FinalChecks.Partition.Group036
import FinalChecks.Partition.Group037
import FinalChecks.Partition.Group038
import FinalChecks.Partition.Group039
import FinalChecks.Partition.Group040
import FinalChecks.Partition.Group041
import FinalChecks.Partition.Group042
import FinalChecks.Partition.Group043
import FinalChecks.Partition.Group044
import FinalChecks.Partition.Group045
import FinalChecks.Partition.Group046
import FinalChecks.Partition.Group047
import FinalChecks.Partition.Group048
import FinalChecks.Partition.Group049
import FinalChecks.Partition.Group050
import FinalChecks.Partition.Group051
import FinalChecks.Partition.Group052
import FinalChecks.Partition.Group053
import FinalChecks.Partition.Group054
import FinalChecks.Partition.Group055
import FinalChecks.Partition.Group056
import FinalChecks.Partition.Group057
import FinalChecks.Partition.Group058
import FinalChecks.Partition.Group059
import FinalChecks.Partition.Group060
import FinalChecks.Partition.Group061
import FinalChecks.Partition.Group062
import FinalChecks.Partition.Group063
import FinalChecks.Partition.Group064
import FinalChecks.Partition.Group065
import FinalChecks.Partition.Group066
import FinalChecks.Partition.Group067
import FinalChecks.Partition.Group068
import FinalChecks.Partition.Group069
import FinalChecks.Partition.Group070
import FinalChecks.Partition.Group071
import FinalChecks.Partition.Group072
import FinalChecks.Partition.Group073
import FinalChecks.Partition.Group074
import FinalChecks.Partition.Group075
import FinalChecks.Partition.Group076
import FinalChecks.Partition.Group077
import FinalChecks.Partition.Group078
import FinalChecks.Partition.Group079
import FinalChecks.Partition.Group080
import FinalChecks.Partition.Group081
import FinalChecks.Partition.Group082
import FinalChecks.Partition.Group083
import FinalChecks.Partition.Group084
import FinalChecks.Partition.Group085
import FinalChecks.Partition.Group086
import FinalChecks.Partition.Group087
import FinalChecks.Partition.Group088
import FinalChecks.Partition.Group089
import FinalChecks.Partition.Group090
import FinalChecks.Partition.Group091
import FinalChecks.Partition.Group092
import FinalChecks.Partition.Group093
import FinalChecks.Partition.Group094
import FinalChecks.Partition.Group095
import FinalChecks.Partition.Group096

set_option maxRecDepth 16000
namespace Elkies28.FinalProof

theorem partition_all : FlatLead.scan partitionIndexCheck 0 92638 = true :=
  (FlatLead.scan_join (check := partitionIndexCheck) (start := 0) (left := 46080) (right := 46558)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 0) (left := 23040) (right := 23040)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 0) (left := 11520) (right := 11520)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 0) (left := 5760) (right := 5760)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 0) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 0) (left := 960) (right := 1920)
    partitionGroup000 (FlatLead.scan_join (check := partitionIndexCheck) (start := 960) (left := 960) (right := 960)
    partitionGroup001 partitionGroup002)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 2880) (left := 960) (right := 1920)
    partitionGroup003 (FlatLead.scan_join (check := partitionIndexCheck) (start := 3840) (left := 960) (right := 960)
    partitionGroup004 partitionGroup005))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 5760) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 5760) (left := 960) (right := 1920)
    partitionGroup006 (FlatLead.scan_join (check := partitionIndexCheck) (start := 6720) (left := 960) (right := 960)
    partitionGroup007 partitionGroup008)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 8640) (left := 960) (right := 1920)
    partitionGroup009 (FlatLead.scan_join (check := partitionIndexCheck) (start := 9600) (left := 960) (right := 960)
    partitionGroup010 partitionGroup011)))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 11520) (left := 5760) (right := 5760)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 11520) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 11520) (left := 960) (right := 1920)
    partitionGroup012 (FlatLead.scan_join (check := partitionIndexCheck) (start := 12480) (left := 960) (right := 960)
    partitionGroup013 partitionGroup014)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 14400) (left := 960) (right := 1920)
    partitionGroup015 (FlatLead.scan_join (check := partitionIndexCheck) (start := 15360) (left := 960) (right := 960)
    partitionGroup016 partitionGroup017))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 17280) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 17280) (left := 960) (right := 1920)
    partitionGroup018 (FlatLead.scan_join (check := partitionIndexCheck) (start := 18240) (left := 960) (right := 960)
    partitionGroup019 partitionGroup020)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 20160) (left := 960) (right := 1920)
    partitionGroup021 (FlatLead.scan_join (check := partitionIndexCheck) (start := 21120) (left := 960) (right := 960)
    partitionGroup022 partitionGroup023))))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 23040) (left := 11520) (right := 11520)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 23040) (left := 5760) (right := 5760)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 23040) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 23040) (left := 960) (right := 1920)
    partitionGroup024 (FlatLead.scan_join (check := partitionIndexCheck) (start := 24000) (left := 960) (right := 960)
    partitionGroup025 partitionGroup026)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 25920) (left := 960) (right := 1920)
    partitionGroup027 (FlatLead.scan_join (check := partitionIndexCheck) (start := 26880) (left := 960) (right := 960)
    partitionGroup028 partitionGroup029))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 28800) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 28800) (left := 960) (right := 1920)
    partitionGroup030 (FlatLead.scan_join (check := partitionIndexCheck) (start := 29760) (left := 960) (right := 960)
    partitionGroup031 partitionGroup032)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 31680) (left := 960) (right := 1920)
    partitionGroup033 (FlatLead.scan_join (check := partitionIndexCheck) (start := 32640) (left := 960) (right := 960)
    partitionGroup034 partitionGroup035)))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 34560) (left := 5760) (right := 5760)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 34560) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 34560) (left := 960) (right := 1920)
    partitionGroup036 (FlatLead.scan_join (check := partitionIndexCheck) (start := 35520) (left := 960) (right := 960)
    partitionGroup037 partitionGroup038)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 37440) (left := 960) (right := 1920)
    partitionGroup039 (FlatLead.scan_join (check := partitionIndexCheck) (start := 38400) (left := 960) (right := 960)
    partitionGroup040 partitionGroup041))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 40320) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 40320) (left := 960) (right := 1920)
    partitionGroup042 (FlatLead.scan_join (check := partitionIndexCheck) (start := 41280) (left := 960) (right := 960)
    partitionGroup043 partitionGroup044)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 43200) (left := 960) (right := 1920)
    partitionGroup045 (FlatLead.scan_join (check := partitionIndexCheck) (start := 44160) (left := 960) (right := 960)
    partitionGroup046 partitionGroup047)))))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 46080) (left := 23040) (right := 23518)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 46080) (left := 11520) (right := 11520)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 46080) (left := 5760) (right := 5760)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 46080) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 46080) (left := 960) (right := 1920)
    partitionGroup048 (FlatLead.scan_join (check := partitionIndexCheck) (start := 47040) (left := 960) (right := 960)
    partitionGroup049 partitionGroup050)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 48960) (left := 960) (right := 1920)
    partitionGroup051 (FlatLead.scan_join (check := partitionIndexCheck) (start := 49920) (left := 960) (right := 960)
    partitionGroup052 partitionGroup053))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 51840) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 51840) (left := 960) (right := 1920)
    partitionGroup054 (FlatLead.scan_join (check := partitionIndexCheck) (start := 52800) (left := 960) (right := 960)
    partitionGroup055 partitionGroup056)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 54720) (left := 960) (right := 1920)
    partitionGroup057 (FlatLead.scan_join (check := partitionIndexCheck) (start := 55680) (left := 960) (right := 960)
    partitionGroup058 partitionGroup059)))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 57600) (left := 5760) (right := 5760)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 57600) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 57600) (left := 960) (right := 1920)
    partitionGroup060 (FlatLead.scan_join (check := partitionIndexCheck) (start := 58560) (left := 960) (right := 960)
    partitionGroup061 partitionGroup062)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 60480) (left := 960) (right := 1920)
    partitionGroup063 (FlatLead.scan_join (check := partitionIndexCheck) (start := 61440) (left := 960) (right := 960)
    partitionGroup064 partitionGroup065))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 63360) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 63360) (left := 960) (right := 1920)
    partitionGroup066 (FlatLead.scan_join (check := partitionIndexCheck) (start := 64320) (left := 960) (right := 960)
    partitionGroup067 partitionGroup068)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 66240) (left := 960) (right := 1920)
    partitionGroup069 (FlatLead.scan_join (check := partitionIndexCheck) (start := 67200) (left := 960) (right := 960)
    partitionGroup070 partitionGroup071))))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 69120) (left := 11520) (right := 11998)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 69120) (left := 5760) (right := 5760)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 69120) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 69120) (left := 960) (right := 1920)
    partitionGroup072 (FlatLead.scan_join (check := partitionIndexCheck) (start := 70080) (left := 960) (right := 960)
    partitionGroup073 partitionGroup074)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 72000) (left := 960) (right := 1920)
    partitionGroup075 (FlatLead.scan_join (check := partitionIndexCheck) (start := 72960) (left := 960) (right := 960)
    partitionGroup076 partitionGroup077))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 74880) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 74880) (left := 960) (right := 1920)
    partitionGroup078 (FlatLead.scan_join (check := partitionIndexCheck) (start := 75840) (left := 960) (right := 960)
    partitionGroup079 partitionGroup080)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 77760) (left := 960) (right := 1920)
    partitionGroup081 (FlatLead.scan_join (check := partitionIndexCheck) (start := 78720) (left := 960) (right := 960)
    partitionGroup082 partitionGroup083)))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 80640) (left := 5760) (right := 6238)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 80640) (left := 2880) (right := 2880)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 80640) (left := 960) (right := 1920)
    partitionGroup084 (FlatLead.scan_join (check := partitionIndexCheck) (start := 81600) (left := 960) (right := 960)
    partitionGroup085 partitionGroup086)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 83520) (left := 960) (right := 1920)
    partitionGroup087 (FlatLead.scan_join (check := partitionIndexCheck) (start := 84480) (left := 960) (right := 960)
    partitionGroup088 partitionGroup089))) (FlatLead.scan_join (check := partitionIndexCheck) (start := 86400) (left := 2880) (right := 3358)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 86400) (left := 960) (right := 1920)
    partitionGroup090 (FlatLead.scan_join (check := partitionIndexCheck) (start := 87360) (left := 960) (right := 960)
    partitionGroup091 partitionGroup092)) (FlatLead.scan_join (check := partitionIndexCheck) (start := 89280) (left := 1920) (right := 1438)
    (FlatLead.scan_join (check := partitionIndexCheck) (start := 89280) (left := 960) (right := 960)
    partitionGroup093 partitionGroup094) (FlatLead.scan_join (check := partitionIndexCheck) (start := 91200) (left := 960) (right := 478)
    partitionGroup095 partitionGroup096)))))))

end Elkies28.FinalProof

#print axioms Elkies28.FinalProof.partition_all
