import K28TwoLocalRawMatrix
import RowOKShards.R000
import RowOKShards.R001
import RowOKShards.R002
import RowOKShards.R003
import RowOKShards.R004
import RowOKShards.R005
import RowOKShards.R006
import RowOKShards.R007
import RowOKShards.R008
import RowOKShards.R009
import RowOKShards.R010
import RowOKShards.R011
import RowOKShards.R012
import RowOKShards.R013
import RowOKShards.R014
import RowOKShards.R015
import RowOKShards.R016
import RowOKShards.R017
import RowOKShards.R018
import RowOKShards.R019
import RowOKShards.R020
import RowOKShards.R021
import RowOKShards.R022
import RowOKShards.R023
import RowOKShards.R024
import RowOKShards.R025
import RowOKShards.R026
import RowOKShards.R027
import RowOKShards.R028
import RowOKShards.R029
import RowOKShards.R030
import RowOKShards.R031
import RowOKShards.R032
import RowOKShards.R033
import RowOKShards.R034
import RowOKShards.R035
import RowOKShards.R036
import RowOKShards.R037
import RowOKShards.R038
import RowOKShards.R039
import RowOKShards.R040
import RowOKShards.R041
import RowOKShards.R042
import RowOKShards.R043
import RowOKShards.R044
import RowOKShards.R045
import RowOKShards.R046
import RowOKShards.R047
import RowOKShards.R048
import RowOKShards.R049
import RowOKShards.R050
import RowOKShards.R051
import RowOKShards.R052
import RowOKShards.R053
import RowOKShards.R054
import RowOKShards.R055
import RowOKShards.R056
import RowOKShards.R057
import RowOKShards.R058
import RowOKShards.R059
import RowOKShards.R060
import RowOKShards.R061
import RowOKShards.R062
import RowOKShards.R063
import RowOKShards.R064
import RowOKShards.R065
import RowOKShards.R066
import RowOKShards.R067
import RowOKShards.R068
import RowOKShards.R069
import RowOKShards.R070
import RowOKShards.R071
import RowOKShards.R072
import RowOKShards.R073
import RowOKShards.R074
import RowOKShards.R075
import RowOKShards.R076
import RowOKShards.R077
import RowOKShards.R078
import RowOKShards.R079
import RowOKShards.R080
import RowOKShards.R081
import RowOKShards.R082
import RowOKShards.R083
import RowOKShards.R084
import RowOKShards.R085
import RowOKShards.R086
import RowOKShards.R087
import RowOKShards.R088
import RowOKShards.R089
import RowOKShards.R090
import RowOKShards.R091
import RowOKShards.R092
import RowOKShards.R093
import RowOKShards.R094
import RowOKShards.R095
import RowOKShards.R096
import RowOKShards.R097
import RowOKShards.R098
import RowOKShards.R099
import RowOKShards.R100
import RowOKShards.R101
import RowOKShards.R102
import RowOKShards.R103
import RowOKShards.R104
import RowOKShards.R105
import RowOKShards.R106
import RowOKShards.R107
import RowOKShards.R108
import RowOKShards.R109
import RowOKShards.R110
import RowOKShards.R111
import RowOKShards.R112
import RowOKShards.R113
import RowOKShards.R114
import RowOKShards.R115
import RowOKShards.R116
import RowOKShards.R117
import RowOKShards.R118
import RowOKShards.R119
import RowOKShards.R120
import RowOKShards.R121
import RowOKShards.R122
import RowOKShards.R123
import RowOKShards.R124
import RowOKShards.R125
import RowOKShards.R126
import RowOKShards.R127
import RowOKShards.R128
import RowOKShards.R129
import RowOKShards.R130
import RowOKShards.R131
import RowOKShards.R132
import RowOKShards.R133
import RowOKShards.R134
import RowOKShards.R135
import RowOKShards.R136
import RowOKShards.R137
import RowOKShards.R138
import RowOKShards.R139
import RowOKShards.R140
import RowOKShards.R141
import RowOKShards.R142
import RowOKShards.R143
import RowOKShards.R144
import RowOKShards.R145
import RowOKShards.R146
import RowOKShards.R147
import RowOKShards.R148
import RowOKShards.R149

namespace Elkies28.K28TwoLocal
open Elkies28.FlatLead Elkies28.K28TwoLocal.RowOKShards

theorem RJoin000 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 1000 = true := R000

theorem RJoin001 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 2000 = true := by
  simpa using (scan_join RJoin000 R001)

theorem RJoin002 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 3000 = true := by
  simpa using (scan_join RJoin001 R002)

theorem RJoin003 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 4000 = true := by
  simpa using (scan_join RJoin002 R003)

theorem RJoin004 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 5000 = true := by
  simpa using (scan_join RJoin003 R004)

theorem RJoin005 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 6000 = true := by
  simpa using (scan_join RJoin004 R005)

theorem RJoin006 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 7000 = true := by
  simpa using (scan_join RJoin005 R006)

theorem RJoin007 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 8000 = true := by
  simpa using (scan_join RJoin006 R007)

theorem RJoin008 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 9000 = true := by
  simpa using (scan_join RJoin007 R008)

theorem RJoin009 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 10000 = true := by
  simpa using (scan_join RJoin008 R009)

theorem RJoin010 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 11000 = true := by
  simpa using (scan_join RJoin009 R010)

theorem RJoin011 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 12000 = true := by
  simpa using (scan_join RJoin010 R011)

theorem RJoin012 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 13000 = true := by
  simpa using (scan_join RJoin011 R012)

theorem RJoin013 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 14000 = true := by
  simpa using (scan_join RJoin012 R013)

theorem RJoin014 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 15000 = true := by
  simpa using (scan_join RJoin013 R014)

theorem RJoin015 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 16000 = true := by
  simpa using (scan_join RJoin014 R015)

theorem RJoin016 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 17000 = true := by
  simpa using (scan_join RJoin015 R016)

theorem RJoin017 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 18000 = true := by
  simpa using (scan_join RJoin016 R017)

theorem RJoin018 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 19000 = true := by
  simpa using (scan_join RJoin017 R018)

theorem RJoin019 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 20000 = true := by
  simpa using (scan_join RJoin018 R019)

theorem RJoin020 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 21000 = true := by
  simpa using (scan_join RJoin019 R020)

theorem RJoin021 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 22000 = true := by
  simpa using (scan_join RJoin020 R021)

theorem RJoin022 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 23000 = true := by
  simpa using (scan_join RJoin021 R022)

theorem RJoin023 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 24000 = true := by
  simpa using (scan_join RJoin022 R023)

theorem RJoin024 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 25000 = true := by
  simpa using (scan_join RJoin023 R024)

theorem RJoin025 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 26000 = true := by
  simpa using (scan_join RJoin024 R025)

theorem RJoin026 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 27000 = true := by
  simpa using (scan_join RJoin025 R026)

theorem RJoin027 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 28000 = true := by
  simpa using (scan_join RJoin026 R027)

theorem RJoin028 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 29000 = true := by
  simpa using (scan_join RJoin027 R028)

theorem RJoin029 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 30000 = true := by
  simpa using (scan_join RJoin028 R029)

theorem RJoin030 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 31000 = true := by
  simpa using (scan_join RJoin029 R030)

theorem RJoin031 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 32000 = true := by
  simpa using (scan_join RJoin030 R031)

theorem RJoin032 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 33000 = true := by
  simpa using (scan_join RJoin031 R032)

theorem RJoin033 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 34000 = true := by
  simpa using (scan_join RJoin032 R033)

theorem RJoin034 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 35000 = true := by
  simpa using (scan_join RJoin033 R034)

theorem RJoin035 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 36000 = true := by
  simpa using (scan_join RJoin034 R035)

theorem RJoin036 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 37000 = true := by
  simpa using (scan_join RJoin035 R036)

theorem RJoin037 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 38000 = true := by
  simpa using (scan_join RJoin036 R037)

theorem RJoin038 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 39000 = true := by
  simpa using (scan_join RJoin037 R038)

theorem RJoin039 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 40000 = true := by
  simpa using (scan_join RJoin038 R039)

theorem RJoin040 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 41000 = true := by
  simpa using (scan_join RJoin039 R040)

theorem RJoin041 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 42000 = true := by
  simpa using (scan_join RJoin040 R041)

theorem RJoin042 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 43000 = true := by
  simpa using (scan_join RJoin041 R042)

theorem RJoin043 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 44000 = true := by
  simpa using (scan_join RJoin042 R043)

theorem RJoin044 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 45000 = true := by
  simpa using (scan_join RJoin043 R044)

theorem RJoin045 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 46000 = true := by
  simpa using (scan_join RJoin044 R045)

theorem RJoin046 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 47000 = true := by
  simpa using (scan_join RJoin045 R046)

theorem RJoin047 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 48000 = true := by
  simpa using (scan_join RJoin046 R047)

theorem RJoin048 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 49000 = true := by
  simpa using (scan_join RJoin047 R048)

theorem RJoin049 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 50000 = true := by
  simpa using (scan_join RJoin048 R049)

theorem RJoin050 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 51000 = true := by
  simpa using (scan_join RJoin049 R050)

theorem RJoin051 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 52000 = true := by
  simpa using (scan_join RJoin050 R051)

theorem RJoin052 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 53000 = true := by
  simpa using (scan_join RJoin051 R052)

theorem RJoin053 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 54000 = true := by
  simpa using (scan_join RJoin052 R053)

theorem RJoin054 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 55000 = true := by
  simpa using (scan_join RJoin053 R054)

theorem RJoin055 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 56000 = true := by
  simpa using (scan_join RJoin054 R055)

theorem RJoin056 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 57000 = true := by
  simpa using (scan_join RJoin055 R056)

theorem RJoin057 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 58000 = true := by
  simpa using (scan_join RJoin056 R057)

theorem RJoin058 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 59000 = true := by
  simpa using (scan_join RJoin057 R058)

theorem RJoin059 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 60000 = true := by
  simpa using (scan_join RJoin058 R059)

theorem RJoin060 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 61000 = true := by
  simpa using (scan_join RJoin059 R060)

theorem RJoin061 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 62000 = true := by
  simpa using (scan_join RJoin060 R061)

theorem RJoin062 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 63000 = true := by
  simpa using (scan_join RJoin061 R062)

theorem RJoin063 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 64000 = true := by
  simpa using (scan_join RJoin062 R063)

theorem RJoin064 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 65000 = true := by
  simpa using (scan_join RJoin063 R064)

theorem RJoin065 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 66000 = true := by
  simpa using (scan_join RJoin064 R065)

theorem RJoin066 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 67000 = true := by
  simpa using (scan_join RJoin065 R066)

theorem RJoin067 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 68000 = true := by
  simpa using (scan_join RJoin066 R067)

theorem RJoin068 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 69000 = true := by
  simpa using (scan_join RJoin067 R068)

theorem RJoin069 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 70000 = true := by
  simpa using (scan_join RJoin068 R069)

theorem RJoin070 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 71000 = true := by
  simpa using (scan_join RJoin069 R070)

theorem RJoin071 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 72000 = true := by
  simpa using (scan_join RJoin070 R071)

theorem RJoin072 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 73000 = true := by
  simpa using (scan_join RJoin071 R072)

theorem RJoin073 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 74000 = true := by
  simpa using (scan_join RJoin072 R073)

theorem RJoin074 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 75000 = true := by
  simpa using (scan_join RJoin073 R074)

theorem RJoin075 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 76000 = true := by
  simpa using (scan_join RJoin074 R075)

theorem RJoin076 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 77000 = true := by
  simpa using (scan_join RJoin075 R076)

theorem RJoin077 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 78000 = true := by
  simpa using (scan_join RJoin076 R077)

theorem RJoin078 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 79000 = true := by
  simpa using (scan_join RJoin077 R078)

theorem RJoin079 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 80000 = true := by
  simpa using (scan_join RJoin078 R079)

theorem RJoin080 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 81000 = true := by
  simpa using (scan_join RJoin079 R080)

theorem RJoin081 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 82000 = true := by
  simpa using (scan_join RJoin080 R081)

theorem RJoin082 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 83000 = true := by
  simpa using (scan_join RJoin081 R082)

theorem RJoin083 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 84000 = true := by
  simpa using (scan_join RJoin082 R083)

theorem RJoin084 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 85000 = true := by
  simpa using (scan_join RJoin083 R084)

theorem RJoin085 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 86000 = true := by
  simpa using (scan_join RJoin084 R085)

theorem RJoin086 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 87000 = true := by
  simpa using (scan_join RJoin085 R086)

theorem RJoin087 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 88000 = true := by
  simpa using (scan_join RJoin086 R087)

theorem RJoin088 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 89000 = true := by
  simpa using (scan_join RJoin087 R088)

theorem RJoin089 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 90000 = true := by
  simpa using (scan_join RJoin088 R089)

theorem RJoin090 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 91000 = true := by
  simpa using (scan_join RJoin089 R090)

theorem RJoin091 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 92000 = true := by
  simpa using (scan_join RJoin090 R091)

theorem RJoin092 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 93000 = true := by
  simpa using (scan_join RJoin091 R092)

theorem RJoin093 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 94000 = true := by
  simpa using (scan_join RJoin092 R093)

theorem RJoin094 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 95000 = true := by
  simpa using (scan_join RJoin093 R094)

theorem RJoin095 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 96000 = true := by
  simpa using (scan_join RJoin094 R095)

theorem RJoin096 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 97000 = true := by
  simpa using (scan_join RJoin095 R096)

theorem RJoin097 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 98000 = true := by
  simpa using (scan_join RJoin096 R097)

theorem RJoin098 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 99000 = true := by
  simpa using (scan_join RJoin097 R098)

theorem RJoin099 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 100000 = true := by
  simpa using (scan_join RJoin098 R099)

theorem RJoin100 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 101000 = true := by
  simpa using (scan_join RJoin099 R100)

theorem RJoin101 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 102000 = true := by
  simpa using (scan_join RJoin100 R101)

theorem RJoin102 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 103000 = true := by
  simpa using (scan_join RJoin101 R102)

theorem RJoin103 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 104000 = true := by
  simpa using (scan_join RJoin102 R103)

theorem RJoin104 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 105000 = true := by
  simpa using (scan_join RJoin103 R104)

theorem RJoin105 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 106000 = true := by
  simpa using (scan_join RJoin104 R105)

theorem RJoin106 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 107000 = true := by
  simpa using (scan_join RJoin105 R106)

theorem RJoin107 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 108000 = true := by
  simpa using (scan_join RJoin106 R107)

theorem RJoin108 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 109000 = true := by
  simpa using (scan_join RJoin107 R108)

theorem RJoin109 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 110000 = true := by
  simpa using (scan_join RJoin108 R109)

theorem RJoin110 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 111000 = true := by
  simpa using (scan_join RJoin109 R110)

theorem RJoin111 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 112000 = true := by
  simpa using (scan_join RJoin110 R111)

theorem RJoin112 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 113000 = true := by
  simpa using (scan_join RJoin111 R112)

theorem RJoin113 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 114000 = true := by
  simpa using (scan_join RJoin112 R113)

theorem RJoin114 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 115000 = true := by
  simpa using (scan_join RJoin113 R114)

theorem RJoin115 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 116000 = true := by
  simpa using (scan_join RJoin114 R115)

theorem RJoin116 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 117000 = true := by
  simpa using (scan_join RJoin115 R116)

theorem RJoin117 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 118000 = true := by
  simpa using (scan_join RJoin116 R117)

theorem RJoin118 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 119000 = true := by
  simpa using (scan_join RJoin117 R118)

theorem RJoin119 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 120000 = true := by
  simpa using (scan_join RJoin118 R119)

theorem RJoin120 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 121000 = true := by
  simpa using (scan_join RJoin119 R120)

theorem RJoin121 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 122000 = true := by
  simpa using (scan_join RJoin120 R121)

theorem RJoin122 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 123000 = true := by
  simpa using (scan_join RJoin121 R122)

theorem RJoin123 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 124000 = true := by
  simpa using (scan_join RJoin122 R123)

theorem RJoin124 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 125000 = true := by
  simpa using (scan_join RJoin123 R124)

theorem RJoin125 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 126000 = true := by
  simpa using (scan_join RJoin124 R125)

theorem RJoin126 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 127000 = true := by
  simpa using (scan_join RJoin125 R126)

theorem RJoin127 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 128000 = true := by
  simpa using (scan_join RJoin126 R127)

theorem RJoin128 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 129000 = true := by
  simpa using (scan_join RJoin127 R128)

theorem RJoin129 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 130000 = true := by
  simpa using (scan_join RJoin128 R129)

theorem RJoin130 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 131000 = true := by
  simpa using (scan_join RJoin129 R130)

theorem RJoin131 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 132000 = true := by
  simpa using (scan_join RJoin130 R131)

theorem RJoin132 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 133000 = true := by
  simpa using (scan_join RJoin131 R132)

theorem RJoin133 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 134000 = true := by
  simpa using (scan_join RJoin132 R133)

theorem RJoin134 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 135000 = true := by
  simpa using (scan_join RJoin133 R134)

theorem RJoin135 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 136000 = true := by
  simpa using (scan_join RJoin134 R135)

theorem RJoin136 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 137000 = true := by
  simpa using (scan_join RJoin135 R136)

theorem RJoin137 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 138000 = true := by
  simpa using (scan_join RJoin136 R137)

theorem RJoin138 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 139000 = true := by
  simpa using (scan_join RJoin137 R138)

theorem RJoin139 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 140000 = true := by
  simpa using (scan_join RJoin138 R139)

theorem RJoin140 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 141000 = true := by
  simpa using (scan_join RJoin139 R140)

theorem RJoin141 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 142000 = true := by
  simpa using (scan_join RJoin140 R141)

theorem RJoin142 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 143000 = true := by
  simpa using (scan_join RJoin141 R142)

theorem RJoin143 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 144000 = true := by
  simpa using (scan_join RJoin142 R143)

theorem RJoin144 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 145000 = true := by
  simpa using (scan_join RJoin143 R144)

theorem RJoin145 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 146000 = true := by
  simpa using (scan_join RJoin144 R145)

theorem RJoin146 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 147000 = true := by
  simpa using (scan_join RJoin145 R146)

theorem RJoin147 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 148000 = true := by
  simpa using (scan_join RJoin146 R147)

theorem RJoin148 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 149000 = true := by
  simpa using (scan_join RJoin147 R148)

theorem RJoin149 : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 149155 = true := by
  simpa using (scan_join RJoin148 R149)

/-- Every signed packed raw row is canonical and within its declared 92945 columns. -/
theorem allRowOK_checked : scan (fun r => PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r)) 0 149155 = true := RJoin149

lemma allRowOK (r : Fin 149155) : PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r.val) = true :=
  FlatLead.scan_fin allRowOK_checked r

#print sig allRowOK_checked
#print sig allRowOK
#print axioms allRowOK_checked
#print axioms allRowOK

end Elkies28.K28TwoLocal
