import DirectChecks.Pivot.Group000
import DirectChecks.Pivot.Group001
import DirectChecks.Pivot.Group002
import DirectChecks.Pivot.Group003
import DirectChecks.Pivot.Group004
import DirectChecks.Pivot.Group005
import DirectChecks.Pivot.Group006
import DirectChecks.Pivot.Group007
import DirectChecks.Pivot.Group008
import DirectChecks.Pivot.Group009
import DirectChecks.Pivot.Group010
import DirectChecks.Pivot.Group011
import DirectChecks.Pivot.Group012
import DirectChecks.Pivot.Group013
import DirectChecks.Pivot.Group014
import DirectChecks.Pivot.Group015
import DirectChecks.Pivot.Group016
import DirectChecks.Pivot.Group017
import DirectChecks.Pivot.Group018
import DirectChecks.Pivot.Group019
import DirectChecks.Pivot.Group020
import DirectChecks.Pivot.Group021
import DirectChecks.Pivot.Group022
import DirectChecks.Pivot.Group023
import DirectChecks.Pivot.Group024
import DirectChecks.Pivot.Group025
import DirectChecks.Pivot.Group026
import DirectChecks.Pivot.Group027
import DirectChecks.Pivot.Group028
import DirectChecks.Pivot.Group029
import DirectChecks.Pivot.Group030
import DirectChecks.Pivot.Group031
import DirectChecks.Pivot.Group032
import DirectChecks.Pivot.Group033
import DirectChecks.Pivot.Group034
import DirectChecks.Pivot.Group035
import DirectChecks.Pivot.Group036
import DirectChecks.Pivot.Group037
import DirectChecks.Pivot.Group038
import DirectChecks.Pivot.Group039
import DirectChecks.Pivot.Group040
import DirectChecks.Pivot.Group041
import DirectChecks.Pivot.Group042
import DirectChecks.Pivot.Group043
import DirectChecks.Pivot.Group044
import DirectChecks.Pivot.Group045
import DirectChecks.Pivot.Group046
import DirectChecks.Pivot.Group047
import DirectChecks.Pivot.Group048
import DirectChecks.Pivot.Group049
import DirectChecks.Pivot.Group050
import DirectChecks.Pivot.Group051
import DirectChecks.Pivot.Group052
import DirectChecks.Pivot.Group053
import DirectChecks.Pivot.Group054
import DirectChecks.Pivot.Group055
import DirectChecks.Pivot.Group056
import DirectChecks.Pivot.Group057
import DirectChecks.Pivot.Group058
import DirectChecks.Pivot.Group059
import DirectChecks.Pivot.Group060
import DirectChecks.Pivot.Group061
import DirectChecks.Pivot.Group062
import DirectChecks.Pivot.Group063
import DirectChecks.Pivot.Group064
import DirectChecks.Pivot.Group065
import DirectChecks.Pivot.Group066
import DirectChecks.Pivot.Group067
import DirectChecks.Pivot.Group068
import DirectChecks.Pivot.Group069
import DirectChecks.Pivot.Group070
import DirectChecks.Pivot.Group071
import DirectChecks.Pivot.Group072
import DirectChecks.Pivot.Group073
import DirectChecks.Pivot.Group074
import DirectChecks.Pivot.Group075
import DirectChecks.Pivot.Group076
import DirectChecks.Pivot.Group077
import DirectChecks.Pivot.Group078
import DirectChecks.Pivot.Group079
import DirectChecks.Pivot.Group080
import DirectChecks.Pivot.Group081
import DirectChecks.Pivot.Group082
import DirectChecks.Pivot.Group083
import DirectChecks.Pivot.Group084
import DirectChecks.Pivot.Group085
import DirectChecks.Pivot.Group086
import DirectChecks.Pivot.Group087
import DirectChecks.Pivot.Group088
import DirectChecks.Pivot.Group089
import DirectChecks.Pivot.Group090
import DirectChecks.Pivot.Group091
import DirectChecks.Pivot.Group092
import DirectChecks.Pivot.Group093
import DirectChecks.Pivot.Group094
import DirectChecks.Pivot.Group095
import DirectChecks.Pivot.Group096
import DirectChecks.Pivot.Group097
import DirectChecks.Pivot.Group098
import DirectChecks.Pivot.Group099
import DirectChecks.Pivot.Group100
import DirectChecks.Pivot.Group101
import DirectChecks.Pivot.Group102
import DirectChecks.Pivot.Group103
import DirectChecks.Pivot.Group104
import DirectChecks.Pivot.Group105
import DirectChecks.Pivot.Group106
import DirectChecks.Pivot.Group107
import DirectChecks.Pivot.Group108
import DirectChecks.Pivot.Group109
import DirectChecks.Pivot.Group110
import DirectChecks.Pivot.Group111
import DirectChecks.Pivot.Group112
import DirectChecks.Pivot.Group113
import DirectChecks.Pivot.Group114
import DirectChecks.Pivot.Group115
import DirectChecks.Pivot.Group116
import DirectChecks.Pivot.Group117
import DirectChecks.Pivot.Group118
import DirectChecks.Pivot.Group119
import DirectChecks.Pivot.Group120
import DirectChecks.Pivot.Group121
import DirectChecks.Pivot.Group122
import DirectChecks.Pivot.Group123
import DirectChecks.Pivot.Group124
import DirectChecks.Pivot.Group125
import DirectChecks.Pivot.Group126
import DirectChecks.Pivot.Group127
import DirectChecks.Pivot.Group128
import DirectChecks.Pivot.Group129
import DirectChecks.Pivot.Group130

set_option maxRecDepth 16000
namespace Elkies28.FinalProof

theorem circuit_pivots_all : FlatLead.scan circuitPivotCheck 0 83418 = true :=
  (FlatLead.scan_join (check := circuitPivotCheck) (start := 0) (left := 41600) (right := 41818)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 0) (left := 20480) (right := 21120)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 0) (left := 10240) (right := 10240)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 0) (left := 5120) (right := 5120)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 0) (left := 2560) (right := 2560)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 0) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 0) (left := 640) (right := 640)
    circuitPivotGroup000 circuitPivotGroup001) (FlatLead.scan_join (check := circuitPivotCheck) (start := 1280) (left := 640) (right := 640)
    circuitPivotGroup002 circuitPivotGroup003)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 2560) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 2560) (left := 640) (right := 640)
    circuitPivotGroup004 circuitPivotGroup005) (FlatLead.scan_join (check := circuitPivotCheck) (start := 3840) (left := 640) (right := 640)
    circuitPivotGroup006 circuitPivotGroup007))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 5120) (left := 2560) (right := 2560)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 5120) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 5120) (left := 640) (right := 640)
    circuitPivotGroup008 circuitPivotGroup009) (FlatLead.scan_join (check := circuitPivotCheck) (start := 6400) (left := 640) (right := 640)
    circuitPivotGroup010 circuitPivotGroup011)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 7680) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 7680) (left := 640) (right := 640)
    circuitPivotGroup012 circuitPivotGroup013) (FlatLead.scan_join (check := circuitPivotCheck) (start := 8960) (left := 640) (right := 640)
    circuitPivotGroup014 circuitPivotGroup015)))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 10240) (left := 5120) (right := 5120)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 10240) (left := 2560) (right := 2560)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 10240) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 10240) (left := 640) (right := 640)
    circuitPivotGroup016 circuitPivotGroup017) (FlatLead.scan_join (check := circuitPivotCheck) (start := 11520) (left := 640) (right := 640)
    circuitPivotGroup018 circuitPivotGroup019)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 12800) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 12800) (left := 640) (right := 640)
    circuitPivotGroup020 circuitPivotGroup021) (FlatLead.scan_join (check := circuitPivotCheck) (start := 14080) (left := 640) (right := 640)
    circuitPivotGroup022 circuitPivotGroup023))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 15360) (left := 2560) (right := 2560)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 15360) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 15360) (left := 640) (right := 640)
    circuitPivotGroup024 circuitPivotGroup025) (FlatLead.scan_join (check := circuitPivotCheck) (start := 16640) (left := 640) (right := 640)
    circuitPivotGroup026 circuitPivotGroup027)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 17920) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 17920) (left := 640) (right := 640)
    circuitPivotGroup028 circuitPivotGroup029) (FlatLead.scan_join (check := circuitPivotCheck) (start := 19200) (left := 640) (right := 640)
    circuitPivotGroup030 circuitPivotGroup031))))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 20480) (left := 10240) (right := 10880)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 20480) (left := 5120) (right := 5120)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 20480) (left := 2560) (right := 2560)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 20480) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 20480) (left := 640) (right := 640)
    circuitPivotGroup032 circuitPivotGroup033) (FlatLead.scan_join (check := circuitPivotCheck) (start := 21760) (left := 640) (right := 640)
    circuitPivotGroup034 circuitPivotGroup035)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 23040) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 23040) (left := 640) (right := 640)
    circuitPivotGroup036 circuitPivotGroup037) (FlatLead.scan_join (check := circuitPivotCheck) (start := 24320) (left := 640) (right := 640)
    circuitPivotGroup038 circuitPivotGroup039))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 25600) (left := 2560) (right := 2560)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 25600) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 25600) (left := 640) (right := 640)
    circuitPivotGroup040 circuitPivotGroup041) (FlatLead.scan_join (check := circuitPivotCheck) (start := 26880) (left := 640) (right := 640)
    circuitPivotGroup042 circuitPivotGroup043)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 28160) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 28160) (left := 640) (right := 640)
    circuitPivotGroup044 circuitPivotGroup045) (FlatLead.scan_join (check := circuitPivotCheck) (start := 29440) (left := 640) (right := 640)
    circuitPivotGroup046 circuitPivotGroup047)))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 30720) (left := 5120) (right := 5760)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 30720) (left := 2560) (right := 2560)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 30720) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 30720) (left := 640) (right := 640)
    circuitPivotGroup048 circuitPivotGroup049) (FlatLead.scan_join (check := circuitPivotCheck) (start := 32000) (left := 640) (right := 640)
    circuitPivotGroup050 circuitPivotGroup051)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 33280) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 33280) (left := 640) (right := 640)
    circuitPivotGroup052 circuitPivotGroup053) (FlatLead.scan_join (check := circuitPivotCheck) (start := 34560) (left := 640) (right := 640)
    circuitPivotGroup054 circuitPivotGroup055))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 35840) (left := 2560) (right := 3200)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 35840) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 35840) (left := 640) (right := 640)
    circuitPivotGroup056 circuitPivotGroup057) (FlatLead.scan_join (check := circuitPivotCheck) (start := 37120) (left := 640) (right := 640)
    circuitPivotGroup058 circuitPivotGroup059)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 38400) (left := 1280) (right := 1920)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 38400) (left := 640) (right := 640)
    circuitPivotGroup060 circuitPivotGroup061) (FlatLead.scan_join (check := circuitPivotCheck) (start := 39680) (left := 640) (right := 1280)
    circuitPivotGroup062 (FlatLead.scan_join (check := circuitPivotCheck) (start := 40320) (left := 640) (right := 640)
    circuitPivotGroup063 circuitPivotGroup064))))))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 41600) (left := 21120) (right := 20698)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 41600) (left := 10240) (right := 10880)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 41600) (left := 5120) (right := 5120)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 41600) (left := 2560) (right := 2560)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 41600) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 41600) (left := 640) (right := 640)
    circuitPivotGroup065 circuitPivotGroup066) (FlatLead.scan_join (check := circuitPivotCheck) (start := 42880) (left := 640) (right := 640)
    circuitPivotGroup067 circuitPivotGroup068)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 44160) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 44160) (left := 640) (right := 640)
    circuitPivotGroup069 circuitPivotGroup070) (FlatLead.scan_join (check := circuitPivotCheck) (start := 45440) (left := 640) (right := 640)
    circuitPivotGroup071 circuitPivotGroup072))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 46720) (left := 2560) (right := 2560)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 46720) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 46720) (left := 640) (right := 640)
    circuitPivotGroup073 circuitPivotGroup074) (FlatLead.scan_join (check := circuitPivotCheck) (start := 48000) (left := 640) (right := 640)
    circuitPivotGroup075 circuitPivotGroup076)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 49280) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 49280) (left := 640) (right := 640)
    circuitPivotGroup077 circuitPivotGroup078) (FlatLead.scan_join (check := circuitPivotCheck) (start := 50560) (left := 640) (right := 640)
    circuitPivotGroup079 circuitPivotGroup080)))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 51840) (left := 5120) (right := 5760)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 51840) (left := 2560) (right := 2560)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 51840) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 51840) (left := 640) (right := 640)
    circuitPivotGroup081 circuitPivotGroup082) (FlatLead.scan_join (check := circuitPivotCheck) (start := 53120) (left := 640) (right := 640)
    circuitPivotGroup083 circuitPivotGroup084)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 54400) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 54400) (left := 640) (right := 640)
    circuitPivotGroup085 circuitPivotGroup086) (FlatLead.scan_join (check := circuitPivotCheck) (start := 55680) (left := 640) (right := 640)
    circuitPivotGroup087 circuitPivotGroup088))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 56960) (left := 2560) (right := 3200)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 56960) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 56960) (left := 640) (right := 640)
    circuitPivotGroup089 circuitPivotGroup090) (FlatLead.scan_join (check := circuitPivotCheck) (start := 58240) (left := 640) (right := 640)
    circuitPivotGroup091 circuitPivotGroup092)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 59520) (left := 1280) (right := 1920)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 59520) (left := 640) (right := 640)
    circuitPivotGroup093 circuitPivotGroup094) (FlatLead.scan_join (check := circuitPivotCheck) (start := 60800) (left := 640) (right := 1280)
    circuitPivotGroup095 (FlatLead.scan_join (check := circuitPivotCheck) (start := 61440) (left := 640) (right := 640)
    circuitPivotGroup096 circuitPivotGroup097)))))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 62720) (left := 10240) (right := 10458)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 62720) (left := 5120) (right := 5120)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 62720) (left := 2560) (right := 2560)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 62720) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 62720) (left := 640) (right := 640)
    circuitPivotGroup098 circuitPivotGroup099) (FlatLead.scan_join (check := circuitPivotCheck) (start := 64000) (left := 640) (right := 640)
    circuitPivotGroup100 circuitPivotGroup101)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 65280) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 65280) (left := 640) (right := 640)
    circuitPivotGroup102 circuitPivotGroup103) (FlatLead.scan_join (check := circuitPivotCheck) (start := 66560) (left := 640) (right := 640)
    circuitPivotGroup104 circuitPivotGroup105))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 67840) (left := 2560) (right := 2560)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 67840) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 67840) (left := 640) (right := 640)
    circuitPivotGroup106 circuitPivotGroup107) (FlatLead.scan_join (check := circuitPivotCheck) (start := 69120) (left := 640) (right := 640)
    circuitPivotGroup108 circuitPivotGroup109)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 70400) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 70400) (left := 640) (right := 640)
    circuitPivotGroup110 circuitPivotGroup111) (FlatLead.scan_join (check := circuitPivotCheck) (start := 71680) (left := 640) (right := 640)
    circuitPivotGroup112 circuitPivotGroup113)))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 72960) (left := 5120) (right := 5338)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 72960) (left := 2560) (right := 2560)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 72960) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 72960) (left := 640) (right := 640)
    circuitPivotGroup114 circuitPivotGroup115) (FlatLead.scan_join (check := circuitPivotCheck) (start := 74240) (left := 640) (right := 640)
    circuitPivotGroup116 circuitPivotGroup117)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 75520) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 75520) (left := 640) (right := 640)
    circuitPivotGroup118 circuitPivotGroup119) (FlatLead.scan_join (check := circuitPivotCheck) (start := 76800) (left := 640) (right := 640)
    circuitPivotGroup120 circuitPivotGroup121))) (FlatLead.scan_join (check := circuitPivotCheck) (start := 78080) (left := 2560) (right := 2778)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 78080) (left := 1280) (right := 1280)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 78080) (left := 640) (right := 640)
    circuitPivotGroup122 circuitPivotGroup123) (FlatLead.scan_join (check := circuitPivotCheck) (start := 79360) (left := 640) (right := 640)
    circuitPivotGroup124 circuitPivotGroup125)) (FlatLead.scan_join (check := circuitPivotCheck) (start := 80640) (left := 1280) (right := 1498)
    (FlatLead.scan_join (check := circuitPivotCheck) (start := 80640) (left := 640) (right := 640)
    circuitPivotGroup126 circuitPivotGroup127) (FlatLead.scan_join (check := circuitPivotCheck) (start := 81920) (left := 640) (right := 858)
    circuitPivotGroup128 (FlatLead.scan_join (check := circuitPivotCheck) (start := 82560) (left := 640) (right := 218)
    circuitPivotGroup129 circuitPivotGroup130))))))))

end Elkies28.FinalProof

#print axioms Elkies28.FinalProof.circuit_pivots_all
