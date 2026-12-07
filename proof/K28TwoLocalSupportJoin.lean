import K28TwoLocalSupport
import SupportShards.K000
import SupportShards.K001
import SupportShards.K002
import SupportShards.K003
import SupportShards.K004
import SupportShards.K005
import SupportShards.K006
import SupportShards.K007
import SupportShards.K008
import SupportShards.K009
import SupportShards.K010
import SupportShards.K011
import SupportShards.K012
import SupportShards.K013
import SupportShards.K014
import SupportShards.K015
import SupportShards.K016
import SupportShards.K017
import SupportShards.K018
import SupportShards.K019
import SupportShards.K020
import SupportShards.K021
import SupportShards.K022
import SupportShards.K023
import SupportShards.K024
import SupportShards.K025
import SupportShards.K026
import SupportShards.K027
import SupportShards.K028
import SupportShards.K029
import SupportShards.K030
import SupportShards.K031
import SupportShards.K032
import SupportShards.K033
import SupportShards.K034
import SupportShards.K035
import SupportShards.K036
import SupportShards.K037
import SupportShards.K038
import SupportShards.K039
import SupportShards.K040
import SupportShards.K041
import SupportShards.K042
import SupportShards.K043
import SupportShards.K044
import SupportShards.K045
import SupportShards.K046
import SupportShards.K047
import SupportShards.K048
import SupportShards.K049
import SupportShards.K050
import SupportShards.K051
import SupportShards.K052
import SupportShards.K053
import SupportShards.K054
import SupportShards.K055
import SupportShards.K056
import SupportShards.K057
import SupportShards.K058
import SupportShards.K059
import SupportShards.K060
import SupportShards.K061
import SupportShards.K062
import SupportShards.K063
import SupportShards.K064
import SupportShards.K065
import SupportShards.K066
import SupportShards.K067
import SupportShards.K068
import SupportShards.K069
import SupportShards.K070
import SupportShards.K071
import SupportShards.K072
import SupportShards.K073
import SupportShards.K074
import SupportShards.K075
import SupportShards.K076
import SupportShards.K077
import SupportShards.K078
import SupportShards.K079
import SupportShards.K080
import SupportShards.K081
import SupportShards.K082
import SupportShards.K083
import SupportShards.K084
import SupportShards.K085
import SupportShards.K086
import SupportShards.K087
import SupportShards.K088
import SupportShards.K089
import SupportShards.K090
import SupportShards.K091
import SupportShards.K092

namespace Elkies28.K28TwoLocal
open Elkies28.FlatLead Elkies28.K28TwoLocal.SupportShards

theorem KJoin000 : scan kernelColOK 0 1000 = true := K000

theorem KJoin001 : scan kernelColOK 0 2000 = true := by
  simpa using (scan_join KJoin000 K001)

theorem KJoin002 : scan kernelColOK 0 3000 = true := by
  simpa using (scan_join KJoin001 K002)

theorem KJoin003 : scan kernelColOK 0 4000 = true := by
  simpa using (scan_join KJoin002 K003)

theorem KJoin004 : scan kernelColOK 0 5000 = true := by
  simpa using (scan_join KJoin003 K004)

theorem KJoin005 : scan kernelColOK 0 6000 = true := by
  simpa using (scan_join KJoin004 K005)

theorem KJoin006 : scan kernelColOK 0 7000 = true := by
  simpa using (scan_join KJoin005 K006)

theorem KJoin007 : scan kernelColOK 0 8000 = true := by
  simpa using (scan_join KJoin006 K007)

theorem KJoin008 : scan kernelColOK 0 9000 = true := by
  simpa using (scan_join KJoin007 K008)

theorem KJoin009 : scan kernelColOK 0 10000 = true := by
  simpa using (scan_join KJoin008 K009)

theorem KJoin010 : scan kernelColOK 0 11000 = true := by
  simpa using (scan_join KJoin009 K010)

theorem KJoin011 : scan kernelColOK 0 12000 = true := by
  simpa using (scan_join KJoin010 K011)

theorem KJoin012 : scan kernelColOK 0 13000 = true := by
  simpa using (scan_join KJoin011 K012)

theorem KJoin013 : scan kernelColOK 0 14000 = true := by
  simpa using (scan_join KJoin012 K013)

theorem KJoin014 : scan kernelColOK 0 15000 = true := by
  simpa using (scan_join KJoin013 K014)

theorem KJoin015 : scan kernelColOK 0 16000 = true := by
  simpa using (scan_join KJoin014 K015)

theorem KJoin016 : scan kernelColOK 0 17000 = true := by
  simpa using (scan_join KJoin015 K016)

theorem KJoin017 : scan kernelColOK 0 18000 = true := by
  simpa using (scan_join KJoin016 K017)

theorem KJoin018 : scan kernelColOK 0 19000 = true := by
  simpa using (scan_join KJoin017 K018)

theorem KJoin019 : scan kernelColOK 0 20000 = true := by
  simpa using (scan_join KJoin018 K019)

theorem KJoin020 : scan kernelColOK 0 21000 = true := by
  simpa using (scan_join KJoin019 K020)

theorem KJoin021 : scan kernelColOK 0 22000 = true := by
  simpa using (scan_join KJoin020 K021)

theorem KJoin022 : scan kernelColOK 0 23000 = true := by
  simpa using (scan_join KJoin021 K022)

theorem KJoin023 : scan kernelColOK 0 24000 = true := by
  simpa using (scan_join KJoin022 K023)

theorem KJoin024 : scan kernelColOK 0 25000 = true := by
  simpa using (scan_join KJoin023 K024)

theorem KJoin025 : scan kernelColOK 0 26000 = true := by
  simpa using (scan_join KJoin024 K025)

theorem KJoin026 : scan kernelColOK 0 27000 = true := by
  simpa using (scan_join KJoin025 K026)

theorem KJoin027 : scan kernelColOK 0 28000 = true := by
  simpa using (scan_join KJoin026 K027)

theorem KJoin028 : scan kernelColOK 0 29000 = true := by
  simpa using (scan_join KJoin027 K028)

theorem KJoin029 : scan kernelColOK 0 30000 = true := by
  simpa using (scan_join KJoin028 K029)

theorem KJoin030 : scan kernelColOK 0 31000 = true := by
  simpa using (scan_join KJoin029 K030)

theorem KJoin031 : scan kernelColOK 0 32000 = true := by
  simpa using (scan_join KJoin030 K031)

theorem KJoin032 : scan kernelColOK 0 33000 = true := by
  simpa using (scan_join KJoin031 K032)

theorem KJoin033 : scan kernelColOK 0 34000 = true := by
  simpa using (scan_join KJoin032 K033)

theorem KJoin034 : scan kernelColOK 0 35000 = true := by
  simpa using (scan_join KJoin033 K034)

theorem KJoin035 : scan kernelColOK 0 36000 = true := by
  simpa using (scan_join KJoin034 K035)

theorem KJoin036 : scan kernelColOK 0 37000 = true := by
  simpa using (scan_join KJoin035 K036)

theorem KJoin037 : scan kernelColOK 0 38000 = true := by
  simpa using (scan_join KJoin036 K037)

theorem KJoin038 : scan kernelColOK 0 39000 = true := by
  simpa using (scan_join KJoin037 K038)

theorem KJoin039 : scan kernelColOK 0 40000 = true := by
  simpa using (scan_join KJoin038 K039)

theorem KJoin040 : scan kernelColOK 0 41000 = true := by
  simpa using (scan_join KJoin039 K040)

theorem KJoin041 : scan kernelColOK 0 42000 = true := by
  simpa using (scan_join KJoin040 K041)

theorem KJoin042 : scan kernelColOK 0 43000 = true := by
  simpa using (scan_join KJoin041 K042)

theorem KJoin043 : scan kernelColOK 0 44000 = true := by
  simpa using (scan_join KJoin042 K043)

theorem KJoin044 : scan kernelColOK 0 45000 = true := by
  simpa using (scan_join KJoin043 K044)

theorem KJoin045 : scan kernelColOK 0 46000 = true := by
  simpa using (scan_join KJoin044 K045)

theorem KJoin046 : scan kernelColOK 0 47000 = true := by
  simpa using (scan_join KJoin045 K046)

theorem KJoin047 : scan kernelColOK 0 48000 = true := by
  simpa using (scan_join KJoin046 K047)

theorem KJoin048 : scan kernelColOK 0 49000 = true := by
  simpa using (scan_join KJoin047 K048)

theorem KJoin049 : scan kernelColOK 0 50000 = true := by
  simpa using (scan_join KJoin048 K049)

theorem KJoin050 : scan kernelColOK 0 51000 = true := by
  simpa using (scan_join KJoin049 K050)

theorem KJoin051 : scan kernelColOK 0 52000 = true := by
  simpa using (scan_join KJoin050 K051)

theorem KJoin052 : scan kernelColOK 0 53000 = true := by
  simpa using (scan_join KJoin051 K052)

theorem KJoin053 : scan kernelColOK 0 54000 = true := by
  simpa using (scan_join KJoin052 K053)

theorem KJoin054 : scan kernelColOK 0 55000 = true := by
  simpa using (scan_join KJoin053 K054)

theorem KJoin055 : scan kernelColOK 0 56000 = true := by
  simpa using (scan_join KJoin054 K055)

theorem KJoin056 : scan kernelColOK 0 57000 = true := by
  simpa using (scan_join KJoin055 K056)

theorem KJoin057 : scan kernelColOK 0 58000 = true := by
  simpa using (scan_join KJoin056 K057)

theorem KJoin058 : scan kernelColOK 0 59000 = true := by
  simpa using (scan_join KJoin057 K058)

theorem KJoin059 : scan kernelColOK 0 60000 = true := by
  simpa using (scan_join KJoin058 K059)

theorem KJoin060 : scan kernelColOK 0 61000 = true := by
  simpa using (scan_join KJoin059 K060)

theorem KJoin061 : scan kernelColOK 0 62000 = true := by
  simpa using (scan_join KJoin060 K061)

theorem KJoin062 : scan kernelColOK 0 63000 = true := by
  simpa using (scan_join KJoin061 K062)

theorem KJoin063 : scan kernelColOK 0 64000 = true := by
  simpa using (scan_join KJoin062 K063)

theorem KJoin064 : scan kernelColOK 0 65000 = true := by
  simpa using (scan_join KJoin063 K064)

theorem KJoin065 : scan kernelColOK 0 66000 = true := by
  simpa using (scan_join KJoin064 K065)

theorem KJoin066 : scan kernelColOK 0 67000 = true := by
  simpa using (scan_join KJoin065 K066)

theorem KJoin067 : scan kernelColOK 0 68000 = true := by
  simpa using (scan_join KJoin066 K067)

theorem KJoin068 : scan kernelColOK 0 69000 = true := by
  simpa using (scan_join KJoin067 K068)

theorem KJoin069 : scan kernelColOK 0 70000 = true := by
  simpa using (scan_join KJoin068 K069)

theorem KJoin070 : scan kernelColOK 0 71000 = true := by
  simpa using (scan_join KJoin069 K070)

theorem KJoin071 : scan kernelColOK 0 72000 = true := by
  simpa using (scan_join KJoin070 K071)

theorem KJoin072 : scan kernelColOK 0 73000 = true := by
  simpa using (scan_join KJoin071 K072)

theorem KJoin073 : scan kernelColOK 0 74000 = true := by
  simpa using (scan_join KJoin072 K073)

theorem KJoin074 : scan kernelColOK 0 75000 = true := by
  simpa using (scan_join KJoin073 K074)

theorem KJoin075 : scan kernelColOK 0 76000 = true := by
  simpa using (scan_join KJoin074 K075)

theorem KJoin076 : scan kernelColOK 0 77000 = true := by
  simpa using (scan_join KJoin075 K076)

theorem KJoin077 : scan kernelColOK 0 78000 = true := by
  simpa using (scan_join KJoin076 K077)

theorem KJoin078 : scan kernelColOK 0 79000 = true := by
  simpa using (scan_join KJoin077 K078)

theorem KJoin079 : scan kernelColOK 0 80000 = true := by
  simpa using (scan_join KJoin078 K079)

theorem KJoin080 : scan kernelColOK 0 81000 = true := by
  simpa using (scan_join KJoin079 K080)

theorem KJoin081 : scan kernelColOK 0 82000 = true := by
  simpa using (scan_join KJoin080 K081)

theorem KJoin082 : scan kernelColOK 0 83000 = true := by
  simpa using (scan_join KJoin081 K082)

theorem KJoin083 : scan kernelColOK 0 84000 = true := by
  simpa using (scan_join KJoin082 K083)

theorem KJoin084 : scan kernelColOK 0 85000 = true := by
  simpa using (scan_join KJoin083 K084)

theorem KJoin085 : scan kernelColOK 0 86000 = true := by
  simpa using (scan_join KJoin084 K085)

theorem KJoin086 : scan kernelColOK 0 87000 = true := by
  simpa using (scan_join KJoin085 K086)

theorem KJoin087 : scan kernelColOK 0 88000 = true := by
  simpa using (scan_join KJoin086 K087)

theorem KJoin088 : scan kernelColOK 0 89000 = true := by
  simpa using (scan_join KJoin087 K088)

theorem KJoin089 : scan kernelColOK 0 90000 = true := by
  simpa using (scan_join KJoin088 K089)

theorem KJoin090 : scan kernelColOK 0 91000 = true := by
  simpa using (scan_join KJoin089 K090)

theorem KJoin091 : scan kernelColOK 0 92000 = true := by
  simpa using (scan_join KJoin090 K091)

theorem KJoin092 : scan kernelColOK 0 92945 = true := by
  simpa using (scan_join KJoin091 K092)

/-- All set bits of all twenty packed vectors occur in admitted signed-input columns. -/
theorem allKernelColOK_checked : scan kernelColOK 0 92945 = true := KJoin092

lemma allowed_of_kernelBit {c : Fin 92945} {t : Fin 20} (hbit : (kernelBits t).testBit c.val = true) :
    FullData.ExactInput.allowed c.val = true := by
  have h := FlatLead.scan_fin allKernelColOK_checked c
  simp only [kernelColOK, List.all_eq_true] at h
  have ht := h t.val (List.mem_range.mpr t.isLt)
  have heq : (⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ : Fin 20) = t := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt t.isLt
  rwa [heq, hbit, Bool.not_true, Bool.false_or] at ht

#print sig allKernelColOK_checked
#print sig allowed_of_kernelBit
#print axioms allKernelColOK_checked
#print axioms allowed_of_kernelBit

end Elkies28.K28TwoLocal
