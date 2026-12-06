import PrattCompact
import pratt.K28P000
import pratt.K28P001
import pratt.K28P002
import pratt.K28P004
import pratt.K28P005

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.PrattData
open Elkies28.PrattCompact

def cert_88897 : Cert := ⟨88897, 11, [(2, 6, cert_2), (3, 1, cert_3), (463, 1, cert_463)]⟩
def cert_88919 : Cert := ⟨88919, 23, [(2, 1, cert_2), (23, 1, cert_23), (1933, 1, cert_1933)]⟩
def cert_88937 : Cert := ⟨88937, 3, [(2, 3, cert_2), (11117, 1, cert_11117)]⟩
def cert_88993 : Cert := ⟨88993, 5, [(2, 5, cert_2), (3, 3, cert_3), (103, 1, cert_103)]⟩
def cert_89003 : Cert := ⟨89003, 2, [(2, 1, cert_2), (44501, 1, cert_44501)]⟩
def cert_89009 : Cert := ⟨89009, 3, [(2, 4, cert_2), (5563, 1, cert_5563)]⟩
def cert_89017 : Cert := ⟨89017, 5, [(2, 3, cert_2), (3, 1, cert_3), (3709, 1, cert_3709)]⟩
def cert_89021 : Cert := ⟨89021, 2, [(2, 2, cert_2), (5, 1, cert_5), (4451, 1, cert_4451)]⟩
def cert_89051 : Cert := ⟨89051, 2, [(2, 1, cert_2), (5, 2, cert_5), (13, 1, cert_13), (137, 1, cert_137)]⟩
def cert_89069 : Cert := ⟨89069, 2, [(2, 2, cert_2), (7, 1, cert_7), (3181, 1, cert_3181)]⟩
def cert_89071 : Cert := ⟨89071, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2969, 1, cert_2969)]⟩
def cert_89083 : Cert := ⟨89083, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 2, cert_7), (101, 1, cert_101)]⟩
def cert_89087 : Cert := ⟨89087, 5, [(2, 1, cert_2), (44543, 1, cert_44543)]⟩
def cert_89101 : Cert := ⟨89101, 2, [(2, 2, cert_2), (3, 4, cert_3), (5, 2, cert_5), (11, 1, cert_11)]⟩
def cert_89107 : Cert := ⟨89107, 2, [(2, 1, cert_2), (3, 1, cert_3), (14851, 1, cert_14851)]⟩
def cert_89113 : Cert := ⟨89113, 7, [(2, 3, cert_2), (3, 1, cert_3), (47, 1, cert_47), (79, 1, cert_79)]⟩
def cert_89119 : Cert := ⟨89119, 6, [(2, 1, cert_2), (3, 2, cert_3), (4951, 1, cert_4951)]⟩
def cert_89123 : Cert := ⟨89123, 5, [(2, 1, cert_2), (11, 1, cert_11), (4051, 1, cert_4051)]⟩
def cert_89137 : Cert := ⟨89137, 5, [(2, 4, cert_2), (3, 2, cert_3), (619, 1, cert_619)]⟩
def cert_89153 : Cert := ⟨89153, 3, [(2, 6, cert_2), (7, 1, cert_7), (199, 1, cert_199)]⟩
def cert_89189 : Cert := ⟨89189, 2, [(2, 2, cert_2), (11, 1, cert_11), (2027, 1, cert_2027)]⟩
def cert_89203 : Cert := ⟨89203, 2, [(2, 1, cert_2), (3, 1, cert_3), (14867, 1, cert_14867)]⟩
def cert_89209 : Cert := ⟨89209, 22, [(2, 3, cert_2), (3, 3, cert_3), (7, 1, cert_7), (59, 1, cert_59)]⟩
def cert_89213 : Cert := ⟨89213, 2, [(2, 2, cert_2), (22303, 1, cert_22303)]⟩
def cert_89227 : Cert := ⟨89227, 3, [(2, 1, cert_2), (3, 2, cert_3), (4957, 1, cert_4957)]⟩
def cert_89231 : Cert := ⟨89231, 14, [(2, 1, cert_2), (5, 1, cert_5), (8923, 1, cert_8923)]⟩
def cert_89261 : Cert := ⟨89261, 2, [(2, 2, cert_2), (5, 1, cert_5), (4463, 1, cert_4463)]⟩
def cert_89269 : Cert := ⟨89269, 2, [(2, 2, cert_2), (3, 1, cert_3), (43, 1, cert_43), (173, 1, cert_173)]⟩
def cert_89273 : Cert := ⟨89273, 3, [(2, 3, cert_2), (11159, 1, cert_11159)]⟩
def cert_89293 : Cert := ⟨89293, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1063, 1, cert_1063)]⟩
def cert_89303 : Cert := ⟨89303, 5, [(2, 1, cert_2), (44651, 1, cert_44651)]⟩
def cert_89317 : Cert := ⟨89317, 2, [(2, 2, cert_2), (3, 3, cert_3), (827, 1, cert_827)]⟩
def cert_89363 : Cert := ⟨89363, 5, [(2, 1, cert_2), (7, 1, cert_7), (13, 1, cert_13), (491, 1, cert_491)]⟩
def cert_89371 : Cert := ⟨89371, 2, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (331, 1, cert_331)]⟩
def cert_89381 : Cert := ⟨89381, 2, [(2, 2, cert_2), (5, 1, cert_5), (41, 1, cert_41), (109, 1, cert_109)]⟩
def cert_89387 : Cert := ⟨89387, 2, [(2, 1, cert_2), (11, 1, cert_11), (17, 1, cert_17), (239, 1, cert_239)]⟩
def cert_89399 : Cert := ⟨89399, 7, [(2, 1, cert_2), (44699, 1, cert_44699)]⟩
def cert_89413 : Cert := ⟨89413, 2, [(2, 2, cert_2), (3, 1, cert_3), (7451, 1, cert_7451)]⟩
def cert_89417 : Cert := ⟨89417, 3, [(2, 3, cert_2), (11177, 1, cert_11177)]⟩
def cert_89443 : Cert := ⟨89443, 2, [(2, 1, cert_2), (3, 2, cert_3), (4969, 1, cert_4969)]⟩
def cert_89449 : Cert := ⟨89449, 11, [(2, 3, cert_2), (3, 1, cert_3), (3727, 1, cert_3727)]⟩
def cert_89459 : Cert := ⟨89459, 2, [(2, 1, cert_2), (44729, 1, cert_44729)]⟩
def cert_89477 : Cert := ⟨89477, 2, [(2, 2, cert_2), (22369, 1, cert_22369)]⟩
def cert_89491 : Cert := ⟨89491, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (19, 1, cert_19), (157, 1, cert_157)]⟩
def cert_89501 : Cert := ⟨89501, 2, [(2, 2, cert_2), (5, 3, cert_5), (179, 1, cert_179)]⟩
def cert_89513 : Cert := ⟨89513, 3, [(2, 3, cert_2), (67, 1, cert_67), (167, 1, cert_167)]⟩
def cert_89519 : Cert := ⟨89519, 11, [(2, 1, cert_2), (11, 1, cert_11), (13, 1, cert_13), (313, 1, cert_313)]⟩
def cert_89521 : Cert := ⟨89521, 14, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (373, 1, cert_373)]⟩
def cert_89527 : Cert := ⟨89527, 3, [(2, 1, cert_2), (3, 1, cert_3), (43, 1, cert_43), (347, 1, cert_347)]⟩
def cert_89533 : Cert := ⟨89533, 2, [(2, 2, cert_2), (3, 3, cert_3), (829, 1, cert_829)]⟩
def cert_89561 : Cert := ⟨89561, 3, [(2, 3, cert_2), (5, 1, cert_5), (2239, 1, cert_2239)]⟩
def cert_89563 : Cert := ⟨89563, 2, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (23, 1, cert_23), (59, 1, cert_59)]⟩
def cert_89567 : Cert := ⟨89567, 5, [(2, 1, cert_2), (19, 1, cert_19), (2357, 1, cert_2357)]⟩
def cert_89591 : Cert := ⟨89591, 13, [(2, 1, cert_2), (5, 1, cert_5), (17, 2, cert_17), (31, 1, cert_31)]⟩
def cert_89597 : Cert := ⟨89597, 2, [(2, 2, cert_2), (13, 1, cert_13), (1723, 1, cert_1723)]⟩
def cert_89599 : Cert := ⟨89599, 3, [(2, 1, cert_2), (3, 1, cert_3), (109, 1, cert_109), (137, 1, cert_137)]⟩
def cert_89603 : Cert := ⟨89603, 2, [(2, 1, cert_2), (71, 1, cert_71), (631, 1, cert_631)]⟩
def cert_89611 : Cert := ⟨89611, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (29, 1, cert_29), (103, 1, cert_103)]⟩
def cert_89627 : Cert := ⟨89627, 2, [(2, 1, cert_2), (41, 1, cert_41), (1093, 1, cert_1093)]⟩
def cert_89633 : Cert := ⟨89633, 3, [(2, 5, cert_2), (2801, 1, cert_2801)]⟩
def cert_89653 : Cert := ⟨89653, 17, [(2, 2, cert_2), (3, 1, cert_3), (31, 1, cert_31), (241, 1, cert_241)]⟩
def cert_89657 : Cert := ⟨89657, 3, [(2, 3, cert_2), (7, 1, cert_7), (1601, 1, cert_1601)]⟩
def cert_89659 : Cert := ⟨89659, 10, [(2, 1, cert_2), (3, 2, cert_3), (17, 1, cert_17), (293, 1, cert_293)]⟩
def cert_89669 : Cert := ⟨89669, 2, [(2, 2, cert_2), (29, 1, cert_29), (773, 1, cert_773)]⟩
def cert_89671 : Cert := ⟨89671, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 2, cert_7), (61, 1, cert_61)]⟩
def cert_89681 : Cert := ⟨89681, 3, [(2, 4, cert_2), (5, 1, cert_5), (19, 1, cert_19), (59, 1, cert_59)]⟩
def cert_89689 : Cert := ⟨89689, 7, [(2, 3, cert_2), (3, 1, cert_3), (37, 1, cert_37), (101, 1, cert_101)]⟩
def cert_89753 : Cert := ⟨89753, 3, [(2, 3, cert_2), (13, 1, cert_13), (863, 1, cert_863)]⟩
def cert_89759 : Cert := ⟨89759, 13, [(2, 1, cert_2), (44879, 1, cert_44879)]⟩
def cert_89767 : Cert := ⟨89767, 3, [(2, 1, cert_2), (3, 2, cert_3), (4987, 1, cert_4987)]⟩
def cert_89783 : Cert := ⟨89783, 5, [(2, 1, cert_2), (7, 1, cert_7), (11, 2, cert_11), (53, 1, cert_53)]⟩
def cert_89797 : Cert := ⟨89797, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1069, 1, cert_1069)]⟩
def cert_89809 : Cert := ⟨89809, 7, [(2, 4, cert_2), (3, 1, cert_3), (1871, 1, cert_1871)]⟩
def cert_89819 : Cert := ⟨89819, 2, [(2, 1, cert_2), (44909, 1, cert_44909)]⟩
def cert_89821 : Cert := ⟨89821, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (499, 1, cert_499)]⟩
def cert_89833 : Cert := ⟨89833, 5, [(2, 3, cert_2), (3, 1, cert_3), (19, 1, cert_19), (197, 1, cert_197)]⟩
def cert_89839 : Cert := ⟨89839, 7, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (23, 1, cert_23), (31, 1, cert_31)]⟩
def cert_89867 : Cert := ⟨89867, 2, [(2, 1, cert_2), (7, 3, cert_7), (131, 1, cert_131)]⟩
def cert_89891 : Cert := ⟨89891, 7, [(2, 1, cert_2), (5, 1, cert_5), (89, 1, cert_89), (101, 1, cert_101)]⟩
def cert_89897 : Cert := ⟨89897, 3, [(2, 3, cert_2), (17, 1, cert_17), (661, 1, cert_661)]⟩
def cert_89899 : Cert := ⟨89899, 2, [(2, 1, cert_2), (3, 1, cert_3), (14983, 1, cert_14983)]⟩
def cert_89909 : Cert := ⟨89909, 2, [(2, 2, cert_2), (7, 1, cert_7), (13, 2, cert_13), (19, 1, cert_19)]⟩
def cert_89917 : Cert := ⟨89917, 2, [(2, 2, cert_2), (3, 1, cert_3), (59, 1, cert_59), (127, 1, cert_127)]⟩
def cert_89923 : Cert := ⟨89923, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2141, 1, cert_2141)]⟩
def cert_89939 : Cert := ⟨89939, 2, [(2, 1, cert_2), (193, 1, cert_193), (233, 1, cert_233)]⟩
def cert_89959 : Cert := ⟨89959, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (29, 1, cert_29), (47, 1, cert_47)]⟩
def cert_89963 : Cert := ⟨89963, 2, [(2, 1, cert_2), (31, 1, cert_31), (1451, 1, cert_1451)]⟩
def cert_89977 : Cert := ⟨89977, 5, [(2, 3, cert_2), (3, 1, cert_3), (23, 1, cert_23), (163, 1, cert_163)]⟩
def cert_89983 : Cert := ⟨89983, 3, [(2, 1, cert_2), (3, 2, cert_3), (4999, 1, cert_4999)]⟩
def cert_89989 : Cert := ⟨89989, 2, [(2, 2, cert_2), (3, 1, cert_3), (7499, 1, cert_7499)]⟩
def cert_90001 : Cert := ⟨90001, 13, [(2, 4, cert_2), (3, 2, cert_3), (5, 4, cert_5)]⟩
def cert_90007 : Cert := ⟨90007, 6, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2143, 1, cert_2143)]⟩
def cert_90011 : Cert := ⟨90011, 2, [(2, 1, cert_2), (5, 1, cert_5), (9001, 1, cert_9001)]⟩
def cert_90017 : Cert := ⟨90017, 3, [(2, 5, cert_2), (29, 1, cert_29), (97, 1, cert_97)]⟩
def cert_90019 : Cert := ⟨90019, 14, [(2, 1, cert_2), (3, 3, cert_3), (1667, 1, cert_1667)]⟩
def cert_90023 : Cert := ⟨90023, 5, [(2, 1, cert_2), (19, 1, cert_19), (23, 1, cert_23), (103, 1, cert_103)]⟩
def cert_90031 : Cert := ⟨90031, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (3001, 1, cert_3001)]⟩
def cert_90059 : Cert := ⟨90059, 2, [(2, 1, cert_2), (37, 1, cert_37), (1217, 1, cert_1217)]⟩
def cert_90067 : Cert := ⟨90067, 2, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (883, 1, cert_883)]⟩
def cert_90071 : Cert := ⟨90071, 7, [(2, 1, cert_2), (5, 1, cert_5), (9007, 1, cert_9007)]⟩
def cert_90073 : Cert := ⟨90073, 10, [(2, 3, cert_2), (3, 4, cert_3), (139, 1, cert_139)]⟩
def cert_90089 : Cert := ⟨90089, 3, [(2, 3, cert_2), (11261, 1, cert_11261)]⟩
def cert_90107 : Cert := ⟨90107, 2, [(2, 1, cert_2), (45053, 1, cert_45053)]⟩
def cert_90121 : Cert := ⟨90121, 23, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (751, 1, cert_751)]⟩
def cert_90127 : Cert := ⟨90127, 3, [(2, 1, cert_2), (3, 3, cert_3), (1669, 1, cert_1669)]⟩
def cert_90149 : Cert := ⟨90149, 2, [(2, 2, cert_2), (31, 1, cert_31), (727, 1, cert_727)]⟩
def cert_90163 : Cert := ⟨90163, 2, [(2, 1, cert_2), (3, 2, cert_3), (5009, 1, cert_5009)]⟩
def cert_90173 : Cert := ⟨90173, 2, [(2, 2, cert_2), (22543, 1, cert_22543)]⟩
def cert_90187 : Cert := ⟨90187, 2, [(2, 1, cert_2), (3, 1, cert_3), (15031, 1, cert_15031)]⟩
def cert_90191 : Cert := ⟨90191, 17, [(2, 1, cert_2), (5, 1, cert_5), (29, 1, cert_29), (311, 1, cert_311)]⟩
def cert_90197 : Cert := ⟨90197, 2, [(2, 2, cert_2), (22549, 1, cert_22549)]⟩
def cert_90203 : Cert := ⟨90203, 2, [(2, 1, cert_2), (7, 1, cert_7), (17, 1, cert_17), (379, 1, cert_379)]⟩
def cert_90217 : Cert := ⟨90217, 22, [(2, 3, cert_2), (3, 2, cert_3), (7, 1, cert_7), (179, 1, cert_179)]⟩
def cert_90227 : Cert := ⟨90227, 2, [(2, 1, cert_2), (197, 1, cert_197), (229, 1, cert_229)]⟩
def cert_90239 : Cert := ⟨90239, 7, [(2, 1, cert_2), (45119, 1, cert_45119)]⟩
def cert_90247 : Cert := ⟨90247, 5, [(2, 1, cert_2), (3, 1, cert_3), (13, 2, cert_13), (89, 1, cert_89)]⟩
def cert_90263 : Cert := ⟨90263, 5, [(2, 1, cert_2), (45131, 1, cert_45131)]⟩
def cert_90271 : Cert := ⟨90271, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (17, 1, cert_17), (59, 1, cert_59)]⟩
def cert_90281 : Cert := ⟨90281, 3, [(2, 3, cert_2), (5, 1, cert_5), (37, 1, cert_37), (61, 1, cert_61)]⟩
def cert_90289 : Cert := ⟨90289, 23, [(2, 4, cert_2), (3, 3, cert_3), (11, 1, cert_11), (19, 1, cert_19)]⟩
def cert_90359 : Cert := ⟨90359, 11, [(2, 1, cert_2), (45179, 1, cert_45179)]⟩
def cert_90371 : Cert := ⟨90371, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1291, 1, cert_1291)]⟩
def cert_90373 : Cert := ⟨90373, 5, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (443, 1, cert_443)]⟩
def cert_90379 : Cert := ⟨90379, 2, [(2, 1, cert_2), (3, 2, cert_3), (5021, 1, cert_5021)]⟩
def cert_90401 : Cert := ⟨90401, 6, [(2, 5, cert_2), (5, 2, cert_5), (113, 1, cert_113)]⟩
def cert_90403 : Cert := ⟨90403, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (19, 1, cert_19), (61, 1, cert_61)]⟩
def cert_90407 : Cert := ⟨90407, 5, [(2, 1, cert_2), (17, 1, cert_17), (2659, 1, cert_2659)]⟩
def cert_90439 : Cert := ⟨90439, 13, [(2, 1, cert_2), (3, 1, cert_3), (15073, 1, cert_15073)]⟩
def cert_90473 : Cert := ⟨90473, 3, [(2, 3, cert_2), (43, 1, cert_43), (263, 1, cert_263)]⟩
def cert_90481 : Cert := ⟨90481, 14, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (29, 1, cert_29)]⟩
def cert_90499 : Cert := ⟨90499, 2, [(2, 1, cert_2), (3, 1, cert_3), (15083, 1, cert_15083)]⟩
def cert_90511 : Cert := ⟨90511, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (431, 1, cert_431)]⟩
def cert_90523 : Cert := ⟨90523, 2, [(2, 1, cert_2), (3, 2, cert_3), (47, 1, cert_47), (107, 1, cert_107)]⟩
def cert_90529 : Cert := ⟨90529, 7, [(2, 5, cert_2), (3, 1, cert_3), (23, 1, cert_23), (41, 1, cert_41)]⟩
def cert_90583 : Cert := ⟨90583, 5, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (487, 1, cert_487)]⟩
def cert_90617 : Cert := ⟨90617, 3, [(2, 3, cert_2), (47, 1, cert_47), (241, 1, cert_241)]⟩
def cert_90631 : Cert := ⟨90631, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (19, 1, cert_19), (53, 1, cert_53)]⟩
def cert_90641 : Cert := ⟨90641, 3, [(2, 4, cert_2), (5, 1, cert_5), (11, 1, cert_11), (103, 1, cert_103)]⟩
def cert_90659 : Cert := ⟨90659, 2, [(2, 1, cert_2), (45329, 1, cert_45329)]⟩
def cert_90677 : Cert := ⟨90677, 2, [(2, 2, cert_2), (22669, 1, cert_22669)]⟩
def cert_90697 : Cert := ⟨90697, 5, [(2, 3, cert_2), (3, 1, cert_3), (3779, 1, cert_3779)]⟩
def cert_90731 : Cert := ⟨90731, 2, [(2, 1, cert_2), (5, 1, cert_5), (43, 1, cert_43), (211, 1, cert_211)]⟩
def cert_90749 : Cert := ⟨90749, 2, [(2, 2, cert_2), (7, 2, cert_7), (463, 1, cert_463)]⟩
def cert_90787 : Cert := ⟨90787, 3, [(2, 1, cert_2), (3, 1, cert_3), (15131, 1, cert_15131)]⟩
def cert_90793 : Cert := ⟨90793, 5, [(2, 3, cert_2), (3, 2, cert_3), (13, 1, cert_13), (97, 1, cert_97)]⟩
def cert_90821 : Cert := ⟨90821, 3, [(2, 2, cert_2), (5, 1, cert_5), (19, 1, cert_19), (239, 1, cert_239)]⟩
def cert_90833 : Cert := ⟨90833, 3, [(2, 4, cert_2), (7, 1, cert_7), (811, 1, cert_811)]⟩
def cert_90841 : Cert := ⟨90841, 17, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (757, 1, cert_757)]⟩
def cert_90847 : Cert := ⟨90847, 5, [(2, 1, cert_2), (3, 2, cert_3), (7, 2, cert_7), (103, 1, cert_103)]⟩
def cert_90863 : Cert := ⟨90863, 5, [(2, 1, cert_2), (181, 1, cert_181), (251, 1, cert_251)]⟩
def cert_90887 : Cert := ⟨90887, 5, [(2, 1, cert_2), (29, 1, cert_29), (1567, 1, cert_1567)]⟩
def cert_90901 : Cert := ⟨90901, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 2, cert_5), (101, 1, cert_101)]⟩
def cert_90907 : Cert := ⟨90907, 5, [(2, 1, cert_2), (3, 1, cert_3), (109, 1, cert_109), (139, 1, cert_139)]⟩
def cert_90911 : Cert := ⟨90911, 7, [(2, 1, cert_2), (5, 1, cert_5), (9091, 1, cert_9091)]⟩
def cert_90931 : Cert := ⟨90931, 11, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (433, 1, cert_433)]⟩
def cert_90947 : Cert := ⟨90947, 2, [(2, 1, cert_2), (37, 1, cert_37), (1229, 1, cert_1229)]⟩
def cert_90971 : Cert := ⟨90971, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (827, 1, cert_827)]⟩
def cert_90977 : Cert := ⟨90977, 3, [(2, 5, cert_2), (2843, 1, cert_2843)]⟩
def cert_90989 : Cert := ⟨90989, 2, [(2, 2, cert_2), (23, 2, cert_23), (43, 1, cert_43)]⟩
def cert_90997 : Cert := ⟨90997, 5, [(2, 2, cert_2), (3, 1, cert_3), (7583, 1, cert_7583)]⟩
def cert_91019 : Cert := ⟨91019, 2, [(2, 1, cert_2), (17, 1, cert_17), (2677, 1, cert_2677)]⟩
def cert_91033 : Cert := ⟨91033, 5, [(2, 3, cert_2), (3, 1, cert_3), (3793, 1, cert_3793)]⟩
def cert_91079 : Cert := ⟨91079, 7, [(2, 1, cert_2), (13, 1, cert_13), (31, 1, cert_31), (113, 1, cert_113)]⟩
def cert_91081 : Cert := ⟨91081, 17, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (11, 1, cert_11), (23, 1, cert_23)]⟩
def cert_91097 : Cert := ⟨91097, 3, [(2, 3, cert_2), (59, 1, cert_59), (193, 1, cert_193)]⟩
def cert_91099 : Cert := ⟨91099, 2, [(2, 1, cert_2), (3, 3, cert_3), (7, 1, cert_7), (241, 1, cert_241)]⟩
def cert_91121 : Cert := ⟨91121, 6, [(2, 4, cert_2), (5, 1, cert_5), (17, 1, cert_17), (67, 1, cert_67)]⟩
def cert_91127 : Cert := ⟨91127, 5, [(2, 1, cert_2), (7, 1, cert_7), (23, 1, cert_23), (283, 1, cert_283)]⟩
def cert_91129 : Cert := ⟨91129, 7, [(2, 3, cert_2), (3, 1, cert_3), (3797, 1, cert_3797)]⟩
def cert_91139 : Cert := ⟨91139, 2, [(2, 1, cert_2), (45569, 1, cert_45569)]⟩
def cert_91141 : Cert := ⟨91141, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 2, cert_7), (31, 1, cert_31)]⟩
def cert_91151 : Cert := ⟨91151, 7, [(2, 1, cert_2), (5, 2, cert_5), (1823, 1, cert_1823)]⟩
def cert_91153 : Cert := ⟨91153, 7, [(2, 4, cert_2), (3, 3, cert_3), (211, 1, cert_211)]⟩
def cert_91159 : Cert := ⟨91159, 6, [(2, 1, cert_2), (3, 1, cert_3), (15193, 1, cert_15193)]⟩
def cert_91163 : Cert := ⟨91163, 2, [(2, 1, cert_2), (19, 1, cert_19), (2399, 1, cert_2399)]⟩
def cert_91183 : Cert := ⟨91183, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13), (167, 1, cert_167)]⟩
def cert_91193 : Cert := ⟨91193, 3, [(2, 3, cert_2), (11399, 1, cert_11399)]⟩
def cert_91199 : Cert := ⟨91199, 11, [(2, 1, cert_2), (45599, 1, cert_45599)]⟩
def cert_91229 : Cert := ⟨91229, 2, [(2, 2, cert_2), (22807, 1, cert_22807)]⟩
def cert_91237 : Cert := ⟨91237, 6, [(2, 2, cert_2), (3, 1, cert_3), (7603, 1, cert_7603)]⟩
def cert_91243 : Cert := ⟨91243, 5, [(2, 1, cert_2), (3, 2, cert_3), (37, 1, cert_37), (137, 1, cert_137)]⟩
def cert_91249 : Cert := ⟨91249, 17, [(2, 4, cert_2), (3, 1, cert_3), (1901, 1, cert_1901)]⟩
def cert_91283 : Cert := ⟨91283, 2, [(2, 1, cert_2), (45641, 1, cert_45641)]⟩
def cert_91291 : Cert := ⟨91291, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (179, 1, cert_179)]⟩
def cert_91297 : Cert := ⟨91297, 5, [(2, 5, cert_2), (3, 2, cert_3), (317, 1, cert_317)]⟩
def cert_91303 : Cert := ⟨91303, 3, [(2, 1, cert_2), (3, 1, cert_3), (15217, 1, cert_15217)]⟩
def cert_91331 : Cert := ⟨91331, 2, [(2, 1, cert_2), (5, 1, cert_5), (9133, 1, cert_9133)]⟩
def cert_91367 : Cert := ⟨91367, 11, [(2, 1, cert_2), (11, 1, cert_11), (4153, 1, cert_4153)]⟩
def cert_91369 : Cert := ⟨91369, 7, [(2, 3, cert_2), (3, 5, cert_3), (47, 1, cert_47)]⟩
def cert_91373 : Cert := ⟨91373, 3, [(2, 2, cert_2), (53, 1, cert_53), (431, 1, cert_431)]⟩
def cert_91381 : Cert := ⟨91381, 17, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1523, 1, cert_1523)]⟩
def cert_91397 : Cert := ⟨91397, 2, [(2, 2, cert_2), (73, 1, cert_73), (313, 1, cert_313)]⟩
def cert_91433 : Cert := ⟨91433, 3, [(2, 3, cert_2), (11, 1, cert_11), (1039, 1, cert_1039)]⟩
def cert_91453 : Cert := ⟨91453, 6, [(2, 2, cert_2), (3, 1, cert_3), (7621, 1, cert_7621)]⟩
def cert_91457 : Cert := ⟨91457, 3, [(2, 6, cert_2), (1429, 1, cert_1429)]⟩
def cert_91459 : Cert := ⟨91459, 2, [(2, 1, cert_2), (3, 2, cert_3), (5081, 1, cert_5081)]⟩
def cert_91463 : Cert := ⟨91463, 5, [(2, 1, cert_2), (7, 1, cert_7), (47, 1, cert_47), (139, 1, cert_139)]⟩
def cert_91493 : Cert := ⟨91493, 2, [(2, 2, cert_2), (89, 1, cert_89), (257, 1, cert_257)]⟩
def cert_91499 : Cert := ⟨91499, 2, [(2, 1, cert_2), (11, 1, cert_11), (4159, 1, cert_4159)]⟩
def cert_91513 : Cert := ⟨91513, 10, [(2, 3, cert_2), (3, 2, cert_3), (31, 1, cert_31), (41, 1, cert_41)]⟩
def cert_91529 : Cert := ⟨91529, 3, [(2, 3, cert_2), (17, 1, cert_17), (673, 1, cert_673)]⟩
def cert_91541 : Cert := ⟨91541, 2, [(2, 2, cert_2), (5, 1, cert_5), (23, 1, cert_23), (199, 1, cert_199)]⟩
def cert_91573 : Cert := ⟨91573, 5, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (587, 1, cert_587)]⟩
def cert_91577 : Cert := ⟨91577, 3, [(2, 3, cert_2), (11447, 1, cert_11447)]⟩
def cert_91583 : Cert := ⟨91583, 5, [(2, 1, cert_2), (29, 1, cert_29), (1579, 1, cert_1579)]⟩
def cert_91591 : Cert := ⟨91591, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (43, 1, cert_43), (71, 1, cert_71)]⟩
def cert_91621 : Cert := ⟨91621, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (509, 1, cert_509)]⟩
def cert_91631 : Cert := ⟨91631, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 2, cert_7), (11, 1, cert_11), (17, 1, cert_17)]⟩
def cert_91639 : Cert := ⟨91639, 3, [(2, 1, cert_2), (3, 3, cert_3), (1697, 1, cert_1697)]⟩
def cert_91691 : Cert := ⟨91691, 2, [(2, 1, cert_2), (5, 1, cert_5), (53, 1, cert_53), (173, 1, cert_173)]⟩
def cert_91703 : Cert := ⟨91703, 5, [(2, 1, cert_2), (13, 1, cert_13), (3527, 1, cert_3527)]⟩
def cert_91711 : Cert := ⟨91711, 11, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (1019, 1, cert_1019)]⟩
def cert_91733 : Cert := ⟨91733, 2, [(2, 2, cert_2), (17, 1, cert_17), (19, 1, cert_19), (71, 1, cert_71)]⟩
def cert_91753 : Cert := ⟨91753, 10, [(2, 3, cert_2), (3, 1, cert_3), (3823, 1, cert_3823)]⟩
def cert_91757 : Cert := ⟨91757, 2, [(2, 2, cert_2), (7, 1, cert_7), (29, 1, cert_29), (113, 1, cert_113)]⟩
def cert_91771 : Cert := ⟨91771, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (19, 1, cert_19), (23, 1, cert_23)]⟩
def cert_91781 : Cert := ⟨91781, 2, [(2, 2, cert_2), (5, 1, cert_5), (13, 1, cert_13), (353, 1, cert_353)]⟩
def cert_91801 : Cert := ⟨91801, 13, [(2, 3, cert_2), (3, 3, cert_3), (5, 2, cert_5), (17, 1, cert_17)]⟩
def cert_91807 : Cert := ⟨91807, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (13, 1, cert_13), (107, 1, cert_107)]⟩
def cert_91811 : Cert := ⟨91811, 2, [(2, 1, cert_2), (5, 1, cert_5), (9181, 1, cert_9181)]⟩
def cert_91813 : Cert := ⟨91813, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1093, 1, cert_1093)]⟩
def cert_91823 : Cert := ⟨91823, 5, [(2, 1, cert_2), (31, 1, cert_31), (1481, 1, cert_1481)]⟩
def cert_91837 : Cert := ⟨91837, 2, [(2, 2, cert_2), (3, 2, cert_3), (2551, 1, cert_2551)]⟩
def cert_91841 : Cert := ⟨91841, 3, [(2, 6, cert_2), (5, 1, cert_5), (7, 1, cert_7), (41, 1, cert_41)]⟩
def cert_91867 : Cert := ⟨91867, 2, [(2, 1, cert_2), (3, 1, cert_3), (61, 1, cert_61), (251, 1, cert_251)]⟩
def cert_91873 : Cert := ⟨91873, 5, [(2, 5, cert_2), (3, 2, cert_3), (11, 1, cert_11), (29, 1, cert_29)]⟩
def cert_91909 : Cert := ⟨91909, 2, [(2, 2, cert_2), (3, 3, cert_3), (23, 1, cert_23), (37, 1, cert_37)]⟩
def cert_91939 : Cert := ⟨91939, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (199, 1, cert_199)]⟩
def cert_91943 : Cert := ⟨91943, 5, [(2, 1, cert_2), (45971, 1, cert_45971)]⟩
def cert_91951 : Cert := ⟨91951, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (613, 1, cert_613)]⟩
def cert_91957 : Cert := ⟨91957, 7, [(2, 2, cert_2), (3, 1, cert_3), (79, 1, cert_79), (97, 1, cert_97)]⟩
def cert_91961 : Cert := ⟨91961, 15, [(2, 3, cert_2), (5, 1, cert_5), (11, 2, cert_11), (19, 1, cert_19)]⟩
def cert_91967 : Cert := ⟨91967, 5, [(2, 1, cert_2), (7, 1, cert_7), (6569, 1, cert_6569)]⟩
def cert_91969 : Cert := ⟨91969, 13, [(2, 6, cert_2), (3, 1, cert_3), (479, 1, cert_479)]⟩
def cert_92003 : Cert := ⟨92003, 2, [(2, 1, cert_2), (157, 1, cert_157), (293, 1, cert_293)]⟩
def cert_92009 : Cert := ⟨92009, 3, [(2, 3, cert_2), (7, 1, cert_7), (31, 1, cert_31), (53, 1, cert_53)]⟩
def cert_92041 : Cert := ⟨92041, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (59, 1, cert_59)]⟩
def cert_92051 : Cert := ⟨92051, 6, [(2, 1, cert_2), (5, 2, cert_5), (7, 1, cert_7), (263, 1, cert_263)]⟩
def cert_92107 : Cert := ⟨92107, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (17, 1, cert_17), (43, 1, cert_43)]⟩
def cert_92111 : Cert := ⟨92111, 13, [(2, 1, cert_2), (5, 1, cert_5), (61, 1, cert_61), (151, 1, cert_151)]⟩
def cert_92119 : Cert := ⟨92119, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (1181, 1, cert_1181)]⟩
def cert_92143 : Cert := ⟨92143, 5, [(2, 1, cert_2), (3, 2, cert_3), (5119, 1, cert_5119)]⟩
def cert_92153 : Cert := ⟨92153, 3, [(2, 3, cert_2), (11519, 1, cert_11519)]⟩
def cert_92177 : Cert := ⟨92177, 6, [(2, 4, cert_2), (7, 1, cert_7), (823, 1, cert_823)]⟩
def cert_92179 : Cert := ⟨92179, 3, [(2, 1, cert_2), (3, 4, cert_3), (569, 1, cert_569)]⟩
def cert_92189 : Cert := ⟨92189, 2, [(2, 2, cert_2), (19, 1, cert_19), (1213, 1, cert_1213)]⟩
def cert_92219 : Cert := ⟨92219, 2, [(2, 1, cert_2), (7, 2, cert_7), (941, 1, cert_941)]⟩
def cert_92221 : Cert := ⟨92221, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (29, 1, cert_29), (53, 1, cert_53)]⟩
def cert_92227 : Cert := ⟨92227, 3, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (809, 1, cert_809)]⟩
def cert_92233 : Cert := ⟨92233, 5, [(2, 3, cert_2), (3, 3, cert_3), (7, 1, cert_7), (61, 1, cert_61)]⟩
def cert_92237 : Cert := ⟨92237, 2, [(2, 2, cert_2), (23059, 1, cert_23059)]⟩
def cert_92243 : Cert := ⟨92243, 2, [(2, 1, cert_2), (17, 1, cert_17), (2713, 1, cert_2713)]⟩
def cert_92251 : Cert := ⟨92251, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 3, cert_5), (41, 1, cert_41)]⟩
def cert_92269 : Cert := ⟨92269, 10, [(2, 2, cert_2), (3, 2, cert_3), (11, 1, cert_11), (233, 1, cert_233)]⟩
def cert_92311 : Cert := ⟨92311, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (181, 1, cert_181)]⟩
def cert_92317 : Cert := ⟨92317, 6, [(2, 2, cert_2), (3, 1, cert_3), (7, 2, cert_7), (157, 1, cert_157)]⟩
def cert_92333 : Cert := ⟨92333, 2, [(2, 2, cert_2), (41, 1, cert_41), (563, 1, cert_563)]⟩
def cert_92347 : Cert := ⟨92347, 5, [(2, 1, cert_2), (3, 1, cert_3), (15391, 1, cert_15391)]⟩
def cert_92353 : Cert := ⟨92353, 5, [(2, 6, cert_2), (3, 1, cert_3), (13, 1, cert_13), (37, 1, cert_37)]⟩
def cert_92357 : Cert := ⟨92357, 3, [(2, 2, cert_2), (11, 1, cert_11), (2099, 1, cert_2099)]⟩
def cert_92363 : Cert := ⟨92363, 2, [(2, 1, cert_2), (46181, 1, cert_46181)]⟩
def cert_92369 : Cert := ⟨92369, 3, [(2, 4, cert_2), (23, 1, cert_23), (251, 1, cert_251)]⟩
def cert_92383 : Cert := ⟨92383, 3, [(2, 1, cert_2), (3, 1, cert_3), (89, 1, cert_89), (173, 1, cert_173)]⟩
def cert_92399 : Cert := ⟨92399, 13, [(2, 1, cert_2), (46199, 1, cert_46199)]⟩
def cert_92401 : Cert := ⟨92401, 34, [(2, 4, cert_2), (3, 1, cert_3), (5, 2, cert_5), (7, 1, cert_7), (11, 1, cert_11)]⟩
def cert_92413 : Cert := ⟨92413, 2, [(2, 2, cert_2), (3, 2, cert_3), (17, 1, cert_17), (151, 1, cert_151)]⟩
def cert_92419 : Cert := ⟨92419, 2, [(2, 1, cert_2), (3, 1, cert_3), (73, 1, cert_73), (211, 1, cert_211)]⟩
def cert_92431 : Cert := ⟨92431, 6, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (13, 1, cert_13), (79, 1, cert_79)]⟩
def cert_92459 : Cert := ⟨92459, 2, [(2, 1, cert_2), (46229, 1, cert_46229)]⟩
def cert_92461 : Cert := ⟨92461, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (67, 1, cert_67)]⟩
def cert_92467 : Cert := ⟨92467, 2, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (467, 1, cert_467)]⟩
def cert_92479 : Cert := ⟨92479, 6, [(2, 1, cert_2), (3, 1, cert_3), (15413, 1, cert_15413)]⟩
def cert_92489 : Cert := ⟨92489, 3, [(2, 3, cert_2), (11, 1, cert_11), (1051, 1, cert_1051)]⟩
def cert_92507 : Cert := ⟨92507, 2, [(2, 1, cert_2), (23, 1, cert_23), (2011, 1, cert_2011)]⟩
def cert_92551 : Cert := ⟨92551, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (617, 1, cert_617)]⟩
def cert_92557 : Cert := ⟨92557, 2, [(2, 2, cert_2), (3, 3, cert_3), (857, 1, cert_857)]⟩
def cert_92567 : Cert := ⟨92567, 5, [(2, 1, cert_2), (31, 1, cert_31), (1493, 1, cert_1493)]⟩
def cert_92569 : Cert := ⟨92569, 31, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (19, 1, cert_19), (29, 1, cert_29)]⟩
def cert_92581 : Cert := ⟨92581, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1543, 1, cert_1543)]⟩
def cert_92593 : Cert := ⟨92593, 5, [(2, 4, cert_2), (3, 2, cert_3), (643, 1, cert_643)]⟩
def cert_92623 : Cert := ⟨92623, 11, [(2, 1, cert_2), (3, 1, cert_3), (43, 1, cert_43), (359, 1, cert_359)]⟩
def cert_92639 : Cert := ⟨92639, 7, [(2, 1, cert_2), (7, 1, cert_7), (13, 1, cert_13), (509, 1, cert_509)]⟩
def cert_92641 : Cert := ⟨92641, 11, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (193, 1, cert_193)]⟩
def cert_92669 : Cert := ⟨92669, 2, [(2, 2, cert_2), (23167, 1, cert_23167)]⟩
def cert_92671 : Cert := ⟨92671, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (3089, 1, cert_3089)]⟩
def cert_92681 : Cert := ⟨92681, 3, [(2, 3, cert_2), (5, 1, cert_5), (7, 1, cert_7), (331, 1, cert_331)]⟩
def cert_92683 : Cert := ⟨92683, 3, [(2, 1, cert_2), (3, 2, cert_3), (19, 1, cert_19), (271, 1, cert_271)]⟩
def cert_92693 : Cert := ⟨92693, 2, [(2, 2, cert_2), (23173, 1, cert_23173)]⟩
def cert_92699 : Cert := ⟨92699, 2, [(2, 1, cert_2), (46349, 1, cert_46349)]⟩
def cert_92707 : Cert := ⟨92707, 2, [(2, 1, cert_2), (3, 1, cert_3), (15451, 1, cert_15451)]⟩
def cert_92717 : Cert := ⟨92717, 2, [(2, 2, cert_2), (13, 1, cert_13), (1783, 1, cert_1783)]⟩
def cert_92723 : Cert := ⟨92723, 2, [(2, 1, cert_2), (7, 1, cert_7), (37, 1, cert_37), (179, 1, cert_179)]⟩
def cert_92737 : Cert := ⟨92737, 5, [(2, 6, cert_2), (3, 2, cert_3), (7, 1, cert_7), (23, 1, cert_23)]⟩
def cert_92753 : Cert := ⟨92753, 3, [(2, 4, cert_2), (11, 1, cert_11), (17, 1, cert_17), (31, 1, cert_31)]⟩
def cert_92761 : Cert := ⟨92761, 26, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (773, 1, cert_773)]⟩
def cert_92767 : Cert := ⟨92767, 3, [(2, 1, cert_2), (3, 1, cert_3), (15461, 1, cert_15461)]⟩
def cert_92779 : Cert := ⟨92779, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (47, 2, cert_47)]⟩
def cert_92789 : Cert := ⟨92789, 2, [(2, 2, cert_2), (23197, 1, cert_23197)]⟩
def cert_92801 : Cert := ⟨92801, 3, [(2, 7, cert_2), (5, 2, cert_5), (29, 1, cert_29)]⟩
def cert_92821 : Cert := ⟨92821, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_92831 : Cert := ⟨92831, 7, [(2, 1, cert_2), (5, 1, cert_5), (9283, 1, cert_9283)]⟩
def cert_92849 : Cert := ⟨92849, 3, [(2, 4, cert_2), (7, 1, cert_7), (829, 1, cert_829)]⟩
def cert_92857 : Cert := ⟨92857, 5, [(2, 3, cert_2), (3, 1, cert_3), (53, 1, cert_53), (73, 1, cert_73)]⟩
def cert_92861 : Cert := ⟨92861, 2, [(2, 2, cert_2), (5, 1, cert_5), (4643, 1, cert_4643)]⟩
def cert_92863 : Cert := ⟨92863, 6, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (11, 1, cert_11), (67, 1, cert_67)]⟩
def cert_92893 : Cert := ⟨92893, 5, [(2, 2, cert_2), (3, 1, cert_3), (7741, 1, cert_7741)]⟩
def cert_92899 : Cert := ⟨92899, 7, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (397, 1, cert_397)]⟩
def cert_92927 : Cert := ⟨92927, 5, [(2, 1, cert_2), (97, 1, cert_97), (479, 1, cert_479)]⟩
def cert_92941 : Cert := ⟨92941, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1549, 1, cert_1549)]⟩
def cert_92951 : Cert := ⟨92951, 11, [(2, 1, cert_2), (5, 2, cert_5), (11, 1, cert_11), (13, 2, cert_13)]⟩
def cert_92957 : Cert := ⟨92957, 2, [(2, 2, cert_2), (17, 1, cert_17), (1367, 1, cert_1367)]⟩
def cert_92959 : Cert := ⟨92959, 6, [(2, 1, cert_2), (3, 1, cert_3), (15493, 1, cert_15493)]⟩
def cert_92987 : Cert := ⟨92987, 2, [(2, 1, cert_2), (19, 1, cert_19), (2447, 1, cert_2447)]⟩
def cert_92993 : Cert := ⟨92993, 3, [(2, 6, cert_2), (1453, 1, cert_1453)]⟩
def cert_93001 : Cert := ⟨93001, 14, [(2, 3, cert_2), (3, 1, cert_3), (5, 3, cert_5), (31, 1, cert_31)]⟩
def cert_93047 : Cert := ⟨93047, 5, [(2, 1, cert_2), (46523, 1, cert_46523)]⟩
def cert_93053 : Cert := ⟨93053, 2, [(2, 2, cert_2), (43, 1, cert_43), (541, 1, cert_541)]⟩
def cert_93059 : Cert := ⟨93059, 2, [(2, 1, cert_2), (7, 1, cert_7), (17, 2, cert_17), (23, 1, cert_23)]⟩
def cert_93077 : Cert := ⟨93077, 2, [(2, 2, cert_2), (23269, 1, cert_23269)]⟩
def cert_93083 : Cert := ⟨93083, 2, [(2, 1, cert_2), (11, 1, cert_11), (4231, 1, cert_4231)]⟩
def cert_93097 : Cert := ⟨93097, 10, [(2, 3, cert_2), (3, 3, cert_3), (431, 1, cert_431)]⟩
def cert_93103 : Cert := ⟨93103, 5, [(2, 1, cert_2), (3, 1, cert_3), (59, 1, cert_59), (263, 1, cert_263)]⟩
def cert_93131 : Cert := ⟨93131, 6, [(2, 1, cert_2), (5, 1, cert_5), (67, 1, cert_67), (139, 1, cert_139)]⟩
def cert_93139 : Cert := ⟨93139, 2, [(2, 1, cert_2), (3, 1, cert_3), (19, 2, cert_19), (43, 1, cert_43)]⟩
def cert_93151 : Cert := ⟨93151, 3, [(2, 1, cert_2), (3, 4, cert_3), (5, 2, cert_5), (23, 1, cert_23)]⟩
def cert_93169 : Cert := ⟨93169, 11, [(2, 4, cert_2), (3, 2, cert_3), (647, 1, cert_647)]⟩
def cert_93179 : Cert := ⟨93179, 2, [(2, 1, cert_2), (46589, 1, cert_46589)]⟩
def cert_93187 : Cert := ⟨93187, 3, [(2, 1, cert_2), (3, 2, cert_3), (31, 1, cert_31), (167, 1, cert_167)]⟩
def cert_93199 : Cert := ⟨93199, 7, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (317, 1, cert_317)]⟩
def cert_93229 : Cert := ⟨93229, 6, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (457, 1, cert_457)]⟩
def cert_93239 : Cert := ⟨93239, 11, [(2, 1, cert_2), (46619, 1, cert_46619)]⟩
def cert_93241 : Cert := ⟨93241, 13, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (37, 1, cert_37)]⟩
def cert_93251 : Cert := ⟨93251, 2, [(2, 1, cert_2), (5, 3, cert_5), (373, 1, cert_373)]⟩
def cert_93253 : Cert := ⟨93253, 2, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (409, 1, cert_409)]⟩
def cert_93257 : Cert := ⟨93257, 3, [(2, 3, cert_2), (11657, 1, cert_11657)]⟩
def cert_93263 : Cert := ⟨93263, 5, [(2, 1, cert_2), (13, 1, cert_13), (17, 1, cert_17), (211, 1, cert_211)]⟩
def cert_93281 : Cert := ⟨93281, 3, [(2, 5, cert_2), (5, 1, cert_5), (11, 1, cert_11), (53, 1, cert_53)]⟩
def cert_93283 : Cert := ⟨93283, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2221, 1, cert_2221)]⟩
def cert_93307 : Cert := ⟨93307, 2, [(2, 1, cert_2), (3, 1, cert_3), (15551, 1, cert_15551)]⟩
def cert_93323 : Cert := ⟨93323, 2, [(2, 1, cert_2), (29, 1, cert_29), (1609, 1, cert_1609)]⟩
def cert_93329 : Cert := ⟨93329, 3, [(2, 4, cert_2), (19, 1, cert_19), (307, 1, cert_307)]⟩
def cert_93337 : Cert := ⟨93337, 5, [(2, 3, cert_2), (3, 1, cert_3), (3889, 1, cert_3889)]⟩
def cert_93371 : Cert := ⟨93371, 2, [(2, 1, cert_2), (5, 1, cert_5), (9337, 1, cert_9337)]⟩
def cert_93377 : Cert := ⟨93377, 3, [(2, 6, cert_2), (1459, 1, cert_1459)]⟩
def cert_93383 : Cert := ⟨93383, 5, [(2, 1, cert_2), (46691, 1, cert_46691)]⟩
def cert_93419 : Cert := ⟨93419, 2, [(2, 1, cert_2), (13, 1, cert_13), (3593, 1, cert_3593)]⟩
def cert_93427 : Cert := ⟨93427, 2, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (677, 1, cert_677)]⟩
def cert_93463 : Cert := ⟨93463, 3, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (421, 1, cert_421)]⟩
def cert_93479 : Cert := ⟨93479, 7, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (607, 1, cert_607)]⟩
def cert_93481 : Cert := ⟨93481, 35, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (19, 1, cert_19), (41, 1, cert_41)]⟩
def cert_93487 : Cert := ⟨93487, 6, [(2, 1, cert_2), (3, 1, cert_3), (15581, 1, cert_15581)]⟩
def cert_93491 : Cert := ⟨93491, 2, [(2, 1, cert_2), (5, 1, cert_5), (9349, 1, cert_9349)]⟩
def cert_93493 : Cert := ⟨93493, 2, [(2, 2, cert_2), (3, 2, cert_3), (7, 2, cert_7), (53, 1, cert_53)]⟩
def cert_93497 : Cert := ⟨93497, 3, [(2, 3, cert_2), (13, 1, cert_13), (29, 1, cert_29), (31, 1, cert_31)]⟩
def cert_93503 : Cert := ⟨93503, 5, [(2, 1, cert_2), (46751, 1, cert_46751)]⟩
def cert_93523 : Cert := ⟨93523, 2, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (13, 1, cert_13), (109, 1, cert_109)]⟩
def cert_93529 : Cert := ⟨93529, 11, [(2, 3, cert_2), (3, 3, cert_3), (433, 1, cert_433)]⟩
def cert_93553 : Cert := ⟨93553, 5, [(2, 4, cert_2), (3, 1, cert_3), (1949, 1, cert_1949)]⟩
def cert_93557 : Cert := ⟨93557, 2, [(2, 2, cert_2), (19, 1, cert_19), (1231, 1, cert_1231)]⟩
def cert_93559 : Cert := ⟨93559, 3, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (503, 1, cert_503)]⟩
def cert_93563 : Cert := ⟨93563, 5, [(2, 1, cert_2), (7, 1, cert_7), (41, 1, cert_41), (163, 1, cert_163)]⟩
def cert_93581 : Cert := ⟨93581, 3, [(2, 2, cert_2), (5, 1, cert_5), (4679, 1, cert_4679)]⟩
def cert_93601 : Cert := ⟨93601, 22, [(2, 5, cert_2), (3, 2, cert_3), (5, 2, cert_5), (13, 1, cert_13)]⟩
def cert_93607 : Cert := ⟨93607, 3, [(2, 1, cert_2), (3, 1, cert_3), (15601, 1, cert_15601)]⟩
def cert_93629 : Cert := ⟨93629, 2, [(2, 2, cert_2), (89, 1, cert_89), (263, 1, cert_263)]⟩
def cert_93637 : Cert := ⟨93637, 5, [(2, 2, cert_2), (3, 4, cert_3), (17, 2, cert_17)]⟩
def cert_93683 : Cert := ⟨93683, 2, [(2, 1, cert_2), (31, 1, cert_31), (1511, 1, cert_1511)]⟩
def cert_93701 : Cert := ⟨93701, 2, [(2, 2, cert_2), (5, 2, cert_5), (937, 1, cert_937)]⟩
def cert_93703 : Cert := ⟨93703, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (23, 1, cert_23), (97, 1, cert_97)]⟩
def cert_93739 : Cert := ⟨93739, 3, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (919, 1, cert_919)]⟩
def cert_93763 : Cert := ⟨93763, 2, [(2, 1, cert_2), (3, 2, cert_3), (5209, 1, cert_5209)]⟩
def cert_93787 : Cert := ⟨93787, 7, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (11, 1, cert_11), (29, 1, cert_29)]⟩
def cert_93809 : Cert := ⟨93809, 3, [(2, 4, cert_2), (11, 1, cert_11), (13, 1, cert_13), (41, 1, cert_41)]⟩
def cert_93811 : Cert := ⟨93811, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (53, 1, cert_53), (59, 1, cert_59)]⟩
def cert_93827 : Cert := ⟨93827, 2, [(2, 1, cert_2), (43, 1, cert_43), (1091, 1, cert_1091)]⟩
def cert_93851 : Cert := ⟨93851, 2, [(2, 1, cert_2), (5, 2, cert_5), (1877, 1, cert_1877)]⟩
def cert_93871 : Cert := ⟨93871, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (149, 1, cert_149)]⟩
def cert_93893 : Cert := ⟨93893, 2, [(2, 2, cert_2), (23473, 1, cert_23473)]⟩
def cert_93901 : Cert := ⟨93901, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (313, 1, cert_313)]⟩
def cert_93911 : Cert := ⟨93911, 11, [(2, 1, cert_2), (5, 1, cert_5), (9391, 1, cert_9391)]⟩
def cert_93913 : Cert := ⟨93913, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13), (43, 1, cert_43)]⟩
def cert_93937 : Cert := ⟨93937, 15, [(2, 4, cert_2), (3, 1, cert_3), (19, 1, cert_19), (103, 1, cert_103)]⟩
def cert_93941 : Cert := ⟨93941, 2, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (11, 1, cert_11), (61, 1, cert_61)]⟩
def cert_93949 : Cert := ⟨93949, 2, [(2, 2, cert_2), (3, 1, cert_3), (7829, 1, cert_7829)]⟩
def cert_93967 : Cert := ⟨93967, 11, [(2, 1, cert_2), (3, 1, cert_3), (15661, 1, cert_15661)]⟩
def cert_93971 : Cert := ⟨93971, 2, [(2, 1, cert_2), (5, 1, cert_5), (9397, 1, cert_9397)]⟩
def cert_93979 : Cert := ⟨93979, 3, [(2, 1, cert_2), (3, 2, cert_3), (23, 1, cert_23), (227, 1, cert_227)]⟩
def cert_93983 : Cert := ⟨93983, 5, [(2, 1, cert_2), (7, 3, cert_7), (137, 1, cert_137)]⟩
def cert_93997 : Cert := ⟨93997, 11, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (373, 1, cert_373)]⟩
def cert_94007 : Cert := ⟨94007, 5, [(2, 1, cert_2), (11, 1, cert_11), (4273, 1, cert_4273)]⟩
def cert_94009 : Cert := ⟨94009, 13, [(2, 3, cert_2), (3, 1, cert_3), (3917, 1, cert_3917)]⟩
def cert_94033 : Cert := ⟨94033, 15, [(2, 4, cert_2), (3, 2, cert_3), (653, 1, cert_653)]⟩
def cert_94049 : Cert := ⟨94049, 3, [(2, 5, cert_2), (2939, 1, cert_2939)]⟩
def cert_94063 : Cert := ⟨94063, 3, [(2, 1, cert_2), (3, 1, cert_3), (61, 1, cert_61), (257, 1, cert_257)]⟩
def cert_94079 : Cert := ⟨94079, 13, [(2, 1, cert_2), (17, 1, cert_17), (2767, 1, cert_2767)]⟩
def cert_94099 : Cert := ⟨94099, 2, [(2, 1, cert_2), (3, 1, cert_3), (15683, 1, cert_15683)]⟩
def cert_94109 : Cert := ⟨94109, 2, [(2, 2, cert_2), (7, 1, cert_7), (3361, 1, cert_3361)]⟩
def cert_94111 : Cert := ⟨94111, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (3137, 1, cert_3137)]⟩
def cert_94117 : Cert := ⟨94117, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (23, 1, cert_23), (31, 1, cert_31)]⟩
def cert_94121 : Cert := ⟨94121, 3, [(2, 3, cert_2), (5, 1, cert_5), (13, 1, cert_13), (181, 1, cert_181)]⟩
def cert_94151 : Cert := ⟨94151, 7, [(2, 1, cert_2), (5, 2, cert_5), (7, 1, cert_7), (269, 1, cert_269)]⟩
def cert_94153 : Cert := ⟨94153, 5, [(2, 3, cert_2), (3, 1, cert_3), (3923, 1, cert_3923)]⟩
def cert_94169 : Cert := ⟨94169, 3, [(2, 3, cert_2), (79, 1, cert_79), (149, 1, cert_149)]⟩
def cert_94201 : Cert := ⟨94201, 11, [(2, 3, cert_2), (3, 1, cert_3), (5, 2, cert_5), (157, 1, cert_157)]⟩
def cert_94219 : Cert := ⟨94219, 3, [(2, 1, cert_2), (3, 1, cert_3), (41, 1, cert_41), (383, 1, cert_383)]⟩
def cert_94229 : Cert := ⟨94229, 2, [(2, 2, cert_2), (23557, 1, cert_23557)]⟩
def cert_94253 : Cert := ⟨94253, 2, [(2, 2, cert_2), (23563, 1, cert_23563)]⟩
def cert_94261 : Cert := ⟨94261, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1571, 1, cert_1571)]⟩
def cert_94291 : Cert := ⟨94291, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (449, 1, cert_449)]⟩
def cert_94307 : Cert := ⟨94307, 2, [(2, 1, cert_2), (61, 1, cert_61), (773, 1, cert_773)]⟩
def cert_94309 : Cert := ⟨94309, 6, [(2, 2, cert_2), (3, 1, cert_3), (29, 1, cert_29), (271, 1, cert_271)]⟩
def cert_94321 : Cert := ⟨94321, 7, [(2, 4, cert_2), (3, 2, cert_3), (5, 1, cert_5), (131, 1, cert_131)]⟩
def cert_94331 : Cert := ⟨94331, 2, [(2, 1, cert_2), (5, 1, cert_5), (9433, 1, cert_9433)]⟩
def cert_94343 : Cert := ⟨94343, 5, [(2, 1, cert_2), (43, 1, cert_43), (1097, 1, cert_1097)]⟩
def cert_94349 : Cert := ⟨94349, 2, [(2, 2, cert_2), (103, 1, cert_103), (229, 1, cert_229)]⟩
def cert_94351 : Cert := ⟨94351, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (17, 1, cert_17), (37, 1, cert_37)]⟩
def cert_94379 : Cert := ⟨94379, 2, [(2, 1, cert_2), (47189, 1, cert_47189)]⟩
def cert_94397 : Cert := ⟨94397, 2, [(2, 2, cert_2), (23599, 1, cert_23599)]⟩
def cert_94421 : Cert := ⟨94421, 2, [(2, 2, cert_2), (5, 1, cert_5), (4721, 1, cert_4721)]⟩
def cert_94427 : Cert := ⟨94427, 2, [(2, 1, cert_2), (31, 1, cert_31), (1523, 1, cert_1523)]⟩
def cert_94433 : Cert := ⟨94433, 5, [(2, 5, cert_2), (13, 1, cert_13), (227, 1, cert_227)]⟩
def cert_94439 : Cert := ⟨94439, 7, [(2, 1, cert_2), (23, 1, cert_23), (2053, 1, cert_2053)]⟩
def cert_94441 : Cert := ⟨94441, 11, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (787, 1, cert_787)]⟩
def cert_94447 : Cert := ⟨94447, 5, [(2, 1, cert_2), (3, 4, cert_3), (11, 1, cert_11), (53, 1, cert_53)]⟩
def cert_94463 : Cert := ⟨94463, 5, [(2, 1, cert_2), (73, 1, cert_73), (647, 1, cert_647)]⟩
def cert_94483 : Cert := ⟨94483, 2, [(2, 1, cert_2), (3, 2, cert_3), (29, 1, cert_29), (181, 1, cert_181)]⟩
def cert_94513 : Cert := ⟨94513, 5, [(2, 4, cert_2), (3, 1, cert_3), (11, 1, cert_11), (179, 1, cert_179)]⟩
def cert_94529 : Cert := ⟨94529, 3, [(2, 6, cert_2), (7, 1, cert_7), (211, 1, cert_211)]⟩
def cert_94531 : Cert := ⟨94531, 10, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (137, 1, cert_137)]⟩
def cert_94541 : Cert := ⟨94541, 2, [(2, 2, cert_2), (5, 1, cert_5), (29, 1, cert_29), (163, 1, cert_163)]⟩
def cert_94543 : Cert := ⟨94543, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2251, 1, cert_2251)]⟩
def cert_94559 : Cert := ⟨94559, 11, [(2, 1, cert_2), (47279, 1, cert_47279)]⟩
def cert_94561 : Cert := ⟨94561, 14, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (197, 1, cert_197)]⟩
def cert_94573 : Cert := ⟨94573, 2, [(2, 2, cert_2), (3, 2, cert_3), (37, 1, cert_37), (71, 1, cert_71)]⟩
def cert_94597 : Cert := ⟨94597, 5, [(2, 2, cert_2), (3, 1, cert_3), (7883, 1, cert_7883)]⟩
def cert_94603 : Cert := ⟨94603, 5, [(2, 1, cert_2), (3, 1, cert_3), (15767, 1, cert_15767)]⟩
def cert_94613 : Cert := ⟨94613, 3, [(2, 2, cert_2), (7, 1, cert_7), (31, 1, cert_31), (109, 1, cert_109)]⟩
def cert_94651 : Cert := ⟨94651, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (631, 1, cert_631)]⟩
def cert_94687 : Cert := ⟨94687, 5, [(2, 1, cert_2), (3, 1, cert_3), (43, 1, cert_43), (367, 1, cert_367)]⟩
def cert_94723 : Cert := ⟨94723, 2, [(2, 1, cert_2), (3, 1, cert_3), (15787, 1, cert_15787)]⟩
def cert_94727 : Cert := ⟨94727, 5, [(2, 1, cert_2), (47363, 1, cert_47363)]⟩
def cert_94747 : Cert := ⟨94747, 2, [(2, 1, cert_2), (3, 1, cert_3), (15791, 1, cert_15791)]⟩
def cert_94771 : Cert := ⟨94771, 10, [(2, 1, cert_2), (3, 6, cert_3), (5, 1, cert_5), (13, 1, cert_13)]⟩
def cert_94781 : Cert := ⟨94781, 2, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (677, 1, cert_677)]⟩
def cert_94789 : Cert := ⟨94789, 2, [(2, 2, cert_2), (3, 2, cert_3), (2633, 1, cert_2633)]⟩
def cert_94793 : Cert := ⟨94793, 3, [(2, 3, cert_2), (17, 2, cert_17), (41, 1, cert_41)]⟩
def cert_94811 : Cert := ⟨94811, 2, [(2, 1, cert_2), (5, 1, cert_5), (19, 1, cert_19), (499, 1, cert_499)]⟩
def cert_94819 : Cert := ⟨94819, 2, [(2, 1, cert_2), (3, 1, cert_3), (15803, 1, cert_15803)]⟩
def cert_94823 : Cert := ⟨94823, 5, [(2, 1, cert_2), (7, 1, cert_7), (13, 1, cert_13), (521, 1, cert_521)]⟩
def cert_94837 : Cert := ⟨94837, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1129, 1, cert_1129)]⟩
def cert_94841 : Cert := ⟨94841, 3, [(2, 3, cert_2), (5, 1, cert_5), (2371, 1, cert_2371)]⟩
def cert_94847 : Cert := ⟨94847, 5, [(2, 1, cert_2), (47, 1, cert_47), (1009, 1, cert_1009)]⟩
def cert_94849 : Cert := ⟨94849, 7, [(2, 7, cert_2), (3, 1, cert_3), (13, 1, cert_13), (19, 1, cert_19)]⟩
def cert_94903 : Cert := ⟨94903, 3, [(2, 1, cert_2), (3, 1, cert_3), (15817, 1, cert_15817)]⟩
def cert_94907 : Cert := ⟨94907, 2, [(2, 1, cert_2), (7, 1, cert_7), (6779, 1, cert_6779)]⟩
def cert_94933 : Cert := ⟨94933, 2, [(2, 2, cert_2), (3, 4, cert_3), (293, 1, cert_293)]⟩
def cert_94949 : Cert := ⟨94949, 2, [(2, 2, cert_2), (7, 1, cert_7), (3391, 1, cert_3391)]⟩
def cert_94993 : Cert := ⟨94993, 10, [(2, 4, cert_2), (3, 1, cert_3), (1979, 1, cert_1979)]⟩
def cert_94999 : Cert := ⟨94999, 3, [(2, 1, cert_2), (3, 1, cert_3), (71, 1, cert_71), (223, 1, cert_223)]⟩
def cert_95003 : Cert := ⟨95003, 2, [(2, 1, cert_2), (47501, 1, cert_47501)]⟩
def cert_95009 : Cert := ⟨95009, 3, [(2, 5, cert_2), (2969, 1, cert_2969)]⟩
def cert_95021 : Cert := ⟨95021, 2, [(2, 2, cert_2), (5, 1, cert_5), (4751, 1, cert_4751)]⟩
def cert_95027 : Cert := ⟨95027, 2, [(2, 1, cert_2), (47513, 1, cert_47513)]⟩
def cert_95063 : Cert := ⟨95063, 5, [(2, 1, cert_2), (11, 1, cert_11), (29, 1, cert_29), (149, 1, cert_149)]⟩
def cert_95083 : Cert := ⟨95083, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (23, 1, cert_23), (53, 1, cert_53)]⟩
def cert_95087 : Cert := ⟨95087, 5, [(2, 1, cert_2), (47543, 1, cert_47543)]⟩
def cert_95107 : Cert := ⟨95107, 5, [(2, 1, cert_2), (3, 1, cert_3), (11, 2, cert_11), (131, 1, cert_131)]⟩
def cert_95131 : Cert := ⟨95131, 7, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (151, 1, cert_151)]⟩
def cert_95143 : Cert := ⟨95143, 3, [(2, 1, cert_2), (3, 1, cert_3), (101, 1, cert_101), (157, 1, cert_157)]⟩
def cert_95153 : Cert := ⟨95153, 3, [(2, 4, cert_2), (19, 1, cert_19), (313, 1, cert_313)]⟩
def cert_95177 : Cert := ⟨95177, 3, [(2, 3, cert_2), (11897, 1, cert_11897)]⟩
def cert_95189 : Cert := ⟨95189, 2, [(2, 2, cert_2), (53, 1, cert_53), (449, 1, cert_449)]⟩
def cert_95191 : Cert := ⟨95191, 13, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (19, 1, cert_19), (167, 1, cert_167)]⟩
def cert_95213 : Cert := ⟨95213, 3, [(2, 2, cert_2), (13, 1, cert_13), (1831, 1, cert_1831)]⟩
def cert_95233 : Cert := ⟨95233, 5, [(2, 10, cert_2), (3, 1, cert_3), (31, 1, cert_31)]⟩
def cert_95239 : Cert := ⟨95239, 7, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (13, 1, cert_13), (37, 1, cert_37)]⟩
def cert_95257 : Cert := ⟨95257, 5, [(2, 3, cert_2), (3, 5, cert_3), (7, 2, cert_7)]⟩
def cert_95261 : Cert := ⟨95261, 2, [(2, 2, cert_2), (5, 1, cert_5), (11, 1, cert_11), (433, 1, cert_433)]⟩
def cert_95273 : Cert := ⟨95273, 3, [(2, 3, cert_2), (11909, 1, cert_11909)]⟩
def cert_95279 : Cert := ⟨95279, 7, [(2, 1, cert_2), (47639, 1, cert_47639)]⟩
def cert_95287 : Cert := ⟨95287, 3, [(2, 1, cert_2), (3, 1, cert_3), (15881, 1, cert_15881)]⟩
def cert_95311 : Cert := ⟨95311, 3, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (353, 1, cert_353)]⟩
def cert_95317 : Cert := ⟨95317, 5, [(2, 2, cert_2), (3, 1, cert_3), (13, 2, cert_13), (47, 1, cert_47)]⟩
def cert_95339 : Cert := ⟨95339, 2, [(2, 1, cert_2), (73, 1, cert_73), (653, 1, cert_653)]⟩
def cert_95369 : Cert := ⟨95369, 3, [(2, 3, cert_2), (7, 1, cert_7), (13, 1, cert_13), (131, 1, cert_131)]⟩
def cert_95383 : Cert := ⟨95383, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (757, 1, cert_757)]⟩
def cert_95401 : Cert := ⟨95401, 7, [(2, 3, cert_2), (3, 2, cert_3), (5, 2, cert_5), (53, 1, cert_53)]⟩
def cert_95413 : Cert := ⟨95413, 2, [(2, 2, cert_2), (3, 1, cert_3), (7951, 1, cert_7951)]⟩
def cert_95419 : Cert := ⟨95419, 3, [(2, 1, cert_2), (3, 4, cert_3), (19, 1, cert_19), (31, 1, cert_31)]⟩
def cert_95429 : Cert := ⟨95429, 2, [(2, 2, cert_2), (23857, 1, cert_23857)]⟩
def cert_95441 : Cert := ⟨95441, 3, [(2, 4, cert_2), (5, 1, cert_5), (1193, 1, cert_1193)]⟩
def cert_95443 : Cert := ⟨95443, 3, [(2, 1, cert_2), (3, 1, cert_3), (15907, 1, cert_15907)]⟩
def cert_95461 : Cert := ⟨95461, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (37, 1, cert_37), (43, 1, cert_43)]⟩
def cert_95467 : Cert := ⟨95467, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2273, 1, cert_2273)]⟩
def cert_95471 : Cert := ⟨95471, 43, [(2, 1, cert_2), (5, 1, cert_5), (9547, 1, cert_9547)]⟩
def cert_95479 : Cert := ⟨95479, 17, [(2, 1, cert_2), (3, 1, cert_3), (15913, 1, cert_15913)]⟩
def cert_95483 : Cert := ⟨95483, 2, [(2, 1, cert_2), (47741, 1, cert_47741)]⟩
def cert_95507 : Cert := ⟨95507, 2, [(2, 1, cert_2), (17, 1, cert_17), (53, 2, cert_53)]⟩
def cert_95527 : Cert := ⟨95527, 3, [(2, 1, cert_2), (3, 3, cert_3), (29, 1, cert_29), (61, 1, cert_61)]⟩
def cert_95531 : Cert := ⟨95531, 2, [(2, 1, cert_2), (5, 1, cert_5), (41, 1, cert_41), (233, 1, cert_233)]⟩
def cert_95539 : Cert := ⟨95539, 3, [(2, 1, cert_2), (3, 1, cert_3), (15923, 1, cert_15923)]⟩
def cert_95549 : Cert := ⟨95549, 2, [(2, 2, cert_2), (23887, 1, cert_23887)]⟩
def cert_95561 : Cert := ⟨95561, 3, [(2, 3, cert_2), (5, 1, cert_5), (2389, 1, cert_2389)]⟩
def cert_95569 : Cert := ⟨95569, 14, [(2, 4, cert_2), (3, 1, cert_3), (11, 1, cert_11), (181, 1, cert_181)]⟩
def cert_95597 : Cert := ⟨95597, 2, [(2, 2, cert_2), (23899, 1, cert_23899)]⟩
def cert_95603 : Cert := ⟨95603, 5, [(2, 1, cert_2), (13, 1, cert_13), (3677, 1, cert_3677)]⟩
def cert_95617 : Cert := ⟨95617, 5, [(2, 7, cert_2), (3, 2, cert_3), (83, 1, cert_83)]⟩
def cert_95621 : Cert := ⟨95621, 3, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (683, 1, cert_683)]⟩
def cert_95629 : Cert := ⟨95629, 2, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (613, 1, cert_613)]⟩
def cert_95633 : Cert := ⟨95633, 3, [(2, 4, cert_2), (43, 1, cert_43), (139, 1, cert_139)]⟩
def cert_95651 : Cert := ⟨95651, 2, [(2, 1, cert_2), (5, 2, cert_5), (1913, 1, cert_1913)]⟩
def cert_95701 : Cert := ⟨95701, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (11, 1, cert_11), (29, 1, cert_29)]⟩
def cert_95707 : Cert := ⟨95707, 2, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (409, 1, cert_409)]⟩
def cert_95713 : Cert := ⟨95713, 5, [(2, 5, cert_2), (3, 1, cert_3), (997, 1, cert_997)]⟩
def cert_95723 : Cert := ⟨95723, 2, [(2, 1, cert_2), (11, 1, cert_11), (19, 1, cert_19), (229, 1, cert_229)]⟩
def cert_95731 : Cert := ⟨95731, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (3191, 1, cert_3191)]⟩
def cert_95737 : Cert := ⟨95737, 5, [(2, 3, cert_2), (3, 1, cert_3), (3989, 1, cert_3989)]⟩
def cert_95747 : Cert := ⟨95747, 5, [(2, 1, cert_2), (7, 2, cert_7), (977, 1, cert_977)]⟩
def cert_95773 : Cert := ⟨95773, 7, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (347, 1, cert_347)]⟩
def cert_95783 : Cert := ⟨95783, 5, [(2, 1, cert_2), (83, 1, cert_83), (577, 1, cert_577)]⟩
def cert_95789 : Cert := ⟨95789, 2, [(2, 2, cert_2), (7, 1, cert_7), (11, 1, cert_11), (311, 1, cert_311)]⟩
def cert_95791 : Cert := ⟨95791, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (31, 1, cert_31), (103, 1, cert_103)]⟩
def cert_95801 : Cert := ⟨95801, 3, [(2, 3, cert_2), (5, 2, cert_5), (479, 1, cert_479)]⟩
def cert_95803 : Cert := ⟨95803, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2281, 1, cert_2281)]⟩
def cert_95813 : Cert := ⟨95813, 2, [(2, 2, cert_2), (17, 1, cert_17), (1409, 1, cert_1409)]⟩
def cert_95819 : Cert := ⟨95819, 2, [(2, 1, cert_2), (23, 1, cert_23), (2083, 1, cert_2083)]⟩
def cert_95857 : Cert := ⟨95857, 10, [(2, 4, cert_2), (3, 1, cert_3), (1997, 1, cert_1997)]⟩
def cert_95873 : Cert := ⟨95873, 3, [(2, 7, cert_2), (7, 1, cert_7), (107, 1, cert_107)]⟩
def cert_95881 : Cert := ⟨95881, 13, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (47, 1, cert_47)]⟩
def cert_95891 : Cert := ⟨95891, 2, [(2, 1, cert_2), (5, 1, cert_5), (43, 1, cert_43), (223, 1, cert_223)]⟩
def cert_95911 : Cert := ⟨95911, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (139, 1, cert_139)]⟩
def cert_95923 : Cert := ⟨95923, 3, [(2, 1, cert_2), (3, 2, cert_3), (73, 2, cert_73)]⟩
def cert_95929 : Cert := ⟨95929, 26, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (571, 1, cert_571)]⟩
def cert_95947 : Cert := ⟨95947, 2, [(2, 1, cert_2), (3, 1, cert_3), (15991, 1, cert_15991)]⟩
def cert_95957 : Cert := ⟨95957, 2, [(2, 2, cert_2), (7, 1, cert_7), (23, 1, cert_23), (149, 1, cert_149)]⟩
def cert_95959 : Cert := ⟨95959, 3, [(2, 1, cert_2), (3, 3, cert_3), (1777, 1, cert_1777)]⟩
def cert_95971 : Cert := ⟨95971, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (457, 1, cert_457)]⟩
def cert_95987 : Cert := ⟨95987, 2, [(2, 1, cert_2), (11, 1, cert_11), (4363, 1, cert_4363)]⟩
def cert_95989 : Cert := ⟨95989, 6, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (421, 1, cert_421)]⟩
def cert_96001 : Cert := ⟨96001, 7, [(2, 8, cert_2), (3, 1, cert_3), (5, 3, cert_5)]⟩
def cert_96013 : Cert := ⟨96013, 2, [(2, 2, cert_2), (3, 3, cert_3), (7, 1, cert_7), (127, 1, cert_127)]⟩
def cert_96017 : Cert := ⟨96017, 3, [(2, 4, cert_2), (17, 1, cert_17), (353, 1, cert_353)]⟩
def cert_96043 : Cert := ⟨96043, 2, [(2, 1, cert_2), (3, 1, cert_3), (16007, 1, cert_16007)]⟩
def cert_96053 : Cert := ⟨96053, 2, [(2, 2, cert_2), (11, 1, cert_11), (37, 1, cert_37), (59, 1, cert_59)]⟩
def cert_96059 : Cert := ⟨96059, 2, [(2, 1, cert_2), (48029, 1, cert_48029)]⟩
def cert_96079 : Cert := ⟨96079, 3, [(2, 1, cert_2), (3, 1, cert_3), (67, 1, cert_67), (239, 1, cert_239)]⟩
def cert_96097 : Cert := ⟨96097, 5, [(2, 5, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (13, 1, cert_13)]⟩
def cert_96137 : Cert := ⟨96137, 3, [(2, 3, cert_2), (61, 1, cert_61), (197, 1, cert_197)]⟩
def cert_96157 : Cert := ⟨96157, 5, [(2, 2, cert_2), (3, 2, cert_3), (2671, 1, cert_2671)]⟩
def cert_96167 : Cert := ⟨96167, 5, [(2, 1, cert_2), (7, 1, cert_7), (6869, 1, cert_6869)]⟩
def cert_96181 : Cert := ⟨96181, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (229, 1, cert_229)]⟩
def cert_96221 : Cert := ⟨96221, 2, [(2, 2, cert_2), (5, 1, cert_5), (17, 1, cert_17), (283, 1, cert_283)]⟩
def cert_96223 : Cert := ⟨96223, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (29, 1, cert_29), (79, 1, cert_79)]⟩
def cert_96233 : Cert := ⟨96233, 3, [(2, 3, cert_2), (23, 1, cert_23), (523, 1, cert_523)]⟩
def cert_96269 : Cert := ⟨96269, 2, [(2, 2, cert_2), (41, 1, cert_41), (587, 1, cert_587)]⟩
def cert_96281 : Cert := ⟨96281, 3, [(2, 3, cert_2), (5, 1, cert_5), (29, 1, cert_29), (83, 1, cert_83)]⟩
def cert_96293 : Cert := ⟨96293, 2, [(2, 2, cert_2), (7, 1, cert_7), (19, 1, cert_19), (181, 1, cert_181)]⟩
def cert_96323 : Cert := ⟨96323, 2, [(2, 1, cert_2), (17, 1, cert_17), (2833, 1, cert_2833)]⟩
def cert_96329 : Cert := ⟨96329, 3, [(2, 3, cert_2), (12041, 1, cert_12041)]⟩
def cert_96337 : Cert := ⟨96337, 5, [(2, 4, cert_2), (3, 3, cert_3), (223, 1, cert_223)]⟩
def cert_96401 : Cert := ⟨96401, 3, [(2, 4, cert_2), (5, 2, cert_5), (241, 1, cert_241)]⟩
def cert_96443 : Cert := ⟨96443, 2, [(2, 1, cert_2), (48221, 1, cert_48221)]⟩
def cert_96451 : Cert := ⟨96451, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (643, 1, cert_643)]⟩
def cert_96457 : Cert := ⟨96457, 5, [(2, 3, cert_2), (3, 1, cert_3), (4019, 1, cert_4019)]⟩
def cert_96461 : Cert := ⟨96461, 2, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (13, 1, cert_13), (53, 1, cert_53)]⟩
def cert_96469 : Cert := ⟨96469, 10, [(2, 2, cert_2), (3, 1, cert_3), (8039, 1, cert_8039)]⟩
def cert_96479 : Cert := ⟨96479, 11, [(2, 1, cert_2), (48239, 1, cert_48239)]⟩
def cert_96493 : Cert := ⟨96493, 5, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (17, 1, cert_17), (43, 1, cert_43)]⟩
def cert_96497 : Cert := ⟨96497, 3, [(2, 4, cert_2), (37, 1, cert_37), (163, 1, cert_163)]⟩
def cert_96517 : Cert := ⟨96517, 2, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (383, 1, cert_383)]⟩
def cert_96527 : Cert := ⟨96527, 5, [(2, 1, cert_2), (17, 2, cert_17), (167, 1, cert_167)]⟩
def cert_96553 : Cert := ⟨96553, 5, [(2, 3, cert_2), (3, 4, cert_3), (149, 1, cert_149)]⟩
def cert_96557 : Cert := ⟨96557, 2, [(2, 2, cert_2), (101, 1, cert_101), (239, 1, cert_239)]⟩
def cert_96581 : Cert := ⟨96581, 2, [(2, 2, cert_2), (5, 1, cert_5), (11, 1, cert_11), (439, 1, cert_439)]⟩
def cert_96587 : Cert := ⟨96587, 2, [(2, 1, cert_2), (7, 1, cert_7), (6899, 1, cert_6899)]⟩
def cert_96643 : Cert := ⟨96643, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (13, 1, cert_13), (59, 1, cert_59)]⟩
def cert_96661 : Cert := ⟨96661, 7, [(2, 2, cert_2), (3, 3, cert_3), (5, 1, cert_5), (179, 1, cert_179)]⟩
def cert_96667 : Cert := ⟨96667, 2, [(2, 1, cert_2), (3, 1, cert_3), (16111, 1, cert_16111)]⟩
def cert_96671 : Cert := ⟨96671, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1381, 1, cert_1381)]⟩
def cert_96697 : Cert := ⟨96697, 7, [(2, 3, cert_2), (3, 2, cert_3), (17, 1, cert_17), (79, 1, cert_79)]⟩
def cert_96703 : Cert := ⟨96703, 3, [(2, 1, cert_2), (3, 1, cert_3), (71, 1, cert_71), (227, 1, cert_227)]⟩
def cert_96731 : Cert := ⟨96731, 2, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (569, 1, cert_569)]⟩
def cert_96737 : Cert := ⟨96737, 3, [(2, 5, cert_2), (3023, 1, cert_3023)]⟩
def cert_96739 : Cert := ⟨96739, 2, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (701, 1, cert_701)]⟩
def cert_96749 : Cert := ⟨96749, 2, [(2, 2, cert_2), (19, 2, cert_19), (67, 1, cert_67)]⟩
def cert_96763 : Cert := ⟨96763, 5, [(2, 1, cert_2), (3, 1, cert_3), (16127, 1, cert_16127)]⟩
def cert_96769 : Cert := ⟨96769, 22, [(2, 9, cert_2), (3, 3, cert_3), (7, 1, cert_7)]⟩
def cert_96779 : Cert := ⟨96779, 2, [(2, 1, cert_2), (11, 1, cert_11), (53, 1, cert_53), (83, 1, cert_83)]⟩
def cert_96787 : Cert := ⟨96787, 2, [(2, 1, cert_2), (3, 2, cert_3), (19, 1, cert_19), (283, 1, cert_283)]⟩
def cert_96797 : Cert := ⟨96797, 2, [(2, 2, cert_2), (7, 1, cert_7), (3457, 1, cert_3457)]⟩
def cert_96799 : Cert := ⟨96799, 6, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (17, 1, cert_17), (73, 1, cert_73)]⟩
def cert_96821 : Cert := ⟨96821, 2, [(2, 2, cert_2), (5, 1, cert_5), (47, 1, cert_47), (103, 1, cert_103)]⟩
def cert_96823 : Cert := ⟨96823, 5, [(2, 1, cert_2), (3, 3, cert_3), (11, 1, cert_11), (163, 1, cert_163)]⟩
def cert_96827 : Cert := ⟨96827, 2, [(2, 1, cert_2), (48413, 1, cert_48413)]⟩
def cert_96851 : Cert := ⟨96851, 2, [(2, 1, cert_2), (5, 2, cert_5), (13, 1, cert_13), (149, 1, cert_149)]⟩
def cert_96857 : Cert := ⟨96857, 3, [(2, 3, cert_2), (12107, 1, cert_12107)]⟩
def cert_96907 : Cert := ⟨96907, 2, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (521, 1, cert_521)]⟩
def cert_96911 : Cert := ⟨96911, 11, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (881, 1, cert_881)]⟩
def cert_96973 : Cert := ⟨96973, 2, [(2, 2, cert_2), (3, 1, cert_3), (8081, 1, cert_8081)]⟩
def cert_96979 : Cert := ⟨96979, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2309, 1, cert_2309)]⟩
def cert_96989 : Cert := ⟨96989, 2, [(2, 2, cert_2), (24247, 1, cert_24247)]⟩
def cert_96997 : Cert := ⟨96997, 2, [(2, 2, cert_2), (3, 1, cert_3), (59, 1, cert_59), (137, 1, cert_137)]⟩
def cert_97001 : Cert := ⟨97001, 3, [(2, 3, cert_2), (5, 3, cert_5), (97, 1, cert_97)]⟩
def cert_97003 : Cert := ⟨97003, 7, [(2, 1, cert_2), (3, 2, cert_3), (17, 1, cert_17), (317, 1, cert_317)]⟩
def cert_97007 : Cert := ⟨97007, 5, [(2, 1, cert_2), (7, 1, cert_7), (13, 2, cert_13), (41, 1, cert_41)]⟩
def cert_97021 : Cert := ⟨97021, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 2, cert_7), (11, 1, cert_11)]⟩
def cert_97039 : Cert := ⟨97039, 3, [(2, 1, cert_2), (3, 4, cert_3), (599, 1, cert_599)]⟩
def cert_97073 : Cert := ⟨97073, 3, [(2, 4, cert_2), (6067, 1, cert_6067)]⟩
def cert_97103 : Cert := ⟨97103, 5, [(2, 1, cert_2), (47, 1, cert_47), (1033, 1, cert_1033)]⟩
def cert_97117 : Cert := ⟨97117, 2, [(2, 2, cert_2), (3, 1, cert_3), (8093, 1, cert_8093)]⟩
def cert_97127 : Cert := ⟨97127, 5, [(2, 1, cert_2), (48563, 1, cert_48563)]⟩
def cert_97169 : Cert := ⟨97169, 3, [(2, 4, cert_2), (6073, 1, cert_6073)]⟩
def cert_97171 : Cert := ⟨97171, 10, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (41, 1, cert_41), (79, 1, cert_79)]⟩
def cert_97177 : Cert := ⟨97177, 5, [(2, 3, cert_2), (3, 1, cert_3), (4049, 1, cert_4049)]⟩
def cert_97187 : Cert := ⟨97187, 2, [(2, 1, cert_2), (48593, 1, cert_48593)]⟩
def cert_97213 : Cert := ⟨97213, 5, [(2, 2, cert_2), (3, 1, cert_3), (8101, 1, cert_8101)]⟩
def cert_97231 : Cert := ⟨97231, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (463, 1, cert_463)]⟩
def cert_97259 : Cert := ⟨97259, 6, [(2, 1, cert_2), (7, 1, cert_7), (6947, 1, cert_6947)]⟩
def cert_97283 : Cert := ⟨97283, 2, [(2, 1, cert_2), (127, 1, cert_127), (383, 1, cert_383)]⟩
def cert_97301 : Cert := ⟨97301, 2, [(2, 2, cert_2), (5, 2, cert_5), (7, 1, cert_7), (139, 1, cert_139)]⟩
def cert_97303 : Cert := ⟨97303, 3, [(2, 1, cert_2), (3, 1, cert_3), (16217, 1, cert_16217)]⟩
def cert_97327 : Cert := ⟨97327, 5, [(2, 1, cert_2), (3, 2, cert_3), (5407, 1, cert_5407)]⟩
def cert_97367 : Cert := ⟨97367, 5, [(2, 1, cert_2), (89, 1, cert_89), (547, 1, cert_547)]⟩
def cert_97379 : Cert := ⟨97379, 2, [(2, 1, cert_2), (181, 1, cert_181), (269, 1, cert_269)]⟩
def cert_97429 : Cert := ⟨97429, 6, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (353, 1, cert_353)]⟩
def cert_97441 : Cert := ⟨97441, 37, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (29, 1, cert_29)]⟩
def cert_97453 : Cert := ⟨97453, 2, [(2, 2, cert_2), (3, 2, cert_3), (2707, 1, cert_2707)]⟩
def cert_97463 : Cert := ⟨97463, 5, [(2, 1, cert_2), (48731, 1, cert_48731)]⟩
def cert_97499 : Cert := ⟨97499, 2, [(2, 1, cert_2), (29, 1, cert_29), (41, 2, cert_41)]⟩
def cert_97501 : Cert := ⟨97501, 7, [(2, 2, cert_2), (3, 1, cert_3), (5, 4, cert_5), (13, 1, cert_13)]⟩
def cert_97511 : Cert := ⟨97511, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 2, cert_7), (199, 1, cert_199)]⟩
def cert_97523 : Cert := ⟨97523, 2, [(2, 1, cert_2), (48761, 1, cert_48761)]⟩
def cert_97547 : Cert := ⟨97547, 2, [(2, 1, cert_2), (17, 1, cert_17), (19, 1, cert_19), (151, 1, cert_151)]⟩
def cert_97571 : Cert := ⟨97571, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (887, 1, cert_887)]⟩
def cert_97577 : Cert := ⟨97577, 3, [(2, 3, cert_2), (12197, 1, cert_12197)]⟩
def cert_97579 : Cert := ⟨97579, 2, [(2, 1, cert_2), (3, 3, cert_3), (13, 1, cert_13), (139, 1, cert_139)]⟩
def cert_97583 : Cert := ⟨97583, 5, [(2, 1, cert_2), (97, 1, cert_97), (503, 1, cert_503)]⟩
def cert_97607 : Cert := ⟨97607, 5, [(2, 1, cert_2), (37, 1, cert_37), (1319, 1, cert_1319)]⟩
def cert_97609 : Cert := ⟨97609, 17, [(2, 3, cert_2), (3, 1, cert_3), (7, 2, cert_7), (83, 1, cert_83)]⟩
def cert_97613 : Cert := ⟨97613, 2, [(2, 2, cert_2), (23, 1, cert_23), (1061, 1, cert_1061)]⟩
def cert_97649 : Cert := ⟨97649, 3, [(2, 4, cert_2), (17, 1, cert_17), (359, 1, cert_359)]⟩
def cert_97651 : Cert := ⟨97651, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 2, cert_5), (7, 1, cert_7), (31, 1, cert_31)]⟩
def cert_97687 : Cert := ⟨97687, 5, [(2, 1, cert_2), (3, 6, cert_3), (67, 1, cert_67)]⟩
def cert_97711 : Cert := ⟨97711, 11, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (3257, 1, cert_3257)]⟩
def cert_97729 : Cert := ⟨97729, 13, [(2, 6, cert_2), (3, 1, cert_3), (509, 1, cert_509)]⟩
def cert_97771 : Cert := ⟨97771, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (3259, 1, cert_3259)]⟩
def cert_97777 : Cert := ⟨97777, 17, [(2, 4, cert_2), (3, 2, cert_3), (7, 1, cert_7), (97, 1, cert_97)]⟩
def cert_97787 : Cert := ⟨97787, 2, [(2, 1, cert_2), (13, 1, cert_13), (3761, 1, cert_3761)]⟩
def cert_97789 : Cert := ⟨97789, 2, [(2, 2, cert_2), (3, 1, cert_3), (29, 1, cert_29), (281, 1, cert_281)]⟩
def cert_97813 : Cert := ⟨97813, 2, [(2, 2, cert_2), (3, 2, cert_3), (11, 1, cert_11), (13, 1, cert_13), (19, 1, cert_19)]⟩
def cert_97829 : Cert := ⟨97829, 2, [(2, 2, cert_2), (37, 1, cert_37), (661, 1, cert_661)]⟩
def cert_97841 : Cert := ⟨97841, 6, [(2, 4, cert_2), (5, 1, cert_5), (1223, 1, cert_1223)]⟩
def cert_97843 : Cert := ⟨97843, 2, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (709, 1, cert_709)]⟩
def cert_97847 : Cert := ⟨97847, 5, [(2, 1, cert_2), (7, 1, cert_7), (29, 1, cert_29), (241, 1, cert_241)]⟩
def cert_97849 : Cert := ⟨97849, 13, [(2, 3, cert_2), (3, 4, cert_3), (151, 1, cert_151)]⟩
def cert_97861 : Cert := ⟨97861, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (233, 1, cert_233)]⟩
def cert_97871 : Cert := ⟨97871, 7, [(2, 1, cert_2), (5, 1, cert_5), (9787, 1, cert_9787)]⟩
def cert_97879 : Cert := ⟨97879, 6, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (1483, 1, cert_1483)]⟩
def cert_97883 : Cert := ⟨97883, 2, [(2, 1, cert_2), (109, 1, cert_109), (449, 1, cert_449)]⟩
def cert_97919 : Cert := ⟨97919, 23, [(2, 1, cert_2), (173, 1, cert_173), (283, 1, cert_283)]⟩
def cert_97927 : Cert := ⟨97927, 3, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (859, 1, cert_859)]⟩
def cert_97931 : Cert := ⟨97931, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1399, 1, cert_1399)]⟩
def cert_97943 : Cert := ⟨97943, 5, [(2, 1, cert_2), (13, 1, cert_13), (3767, 1, cert_3767)]⟩
def cert_97961 : Cert := ⟨97961, 3, [(2, 3, cert_2), (5, 1, cert_5), (31, 1, cert_31), (79, 1, cert_79)]⟩
def cert_97967 : Cert := ⟨97967, 5, [(2, 1, cert_2), (11, 1, cert_11), (61, 1, cert_61), (73, 1, cert_73)]⟩
def cert_97973 : Cert := ⟨97973, 2, [(2, 2, cert_2), (7, 1, cert_7), (3499, 1, cert_3499)]⟩
def cert_98009 : Cert := ⟨98009, 3, [(2, 3, cert_2), (12251, 1, cert_12251)]⟩
def cert_98017 : Cert := ⟨98017, 7, [(2, 5, cert_2), (3, 1, cert_3), (1021, 1, cert_1021)]⟩
def cert_98041 : Cert := ⟨98041, 13, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (19, 1, cert_19), (43, 1, cert_43)]⟩
def cert_98047 : Cert := ⟨98047, 5, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (419, 1, cert_419)]⟩
def cert_98057 : Cert := ⟨98057, 3, [(2, 3, cert_2), (7, 1, cert_7), (17, 1, cert_17), (103, 1, cert_103)]⟩
def cert_98081 : Cert := ⟨98081, 6, [(2, 5, cert_2), (5, 1, cert_5), (613, 1, cert_613)]⟩
def cert_98101 : Cert := ⟨98101, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 2, cert_5), (109, 1, cert_109)]⟩
def cert_98123 : Cert := ⟨98123, 2, [(2, 1, cert_2), (71, 1, cert_71), (691, 1, cert_691)]⟩
def cert_98129 : Cert := ⟨98129, 3, [(2, 4, cert_2), (6133, 1, cert_6133)]⟩
def cert_98143 : Cert := ⟨98143, 5, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (1487, 1, cert_1487)]⟩
def cert_98207 : Cert := ⟨98207, 5, [(2, 1, cert_2), (49103, 1, cert_49103)]⟩
def cert_98221 : Cert := ⟨98221, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1637, 1, cert_1637)]⟩
def cert_98227 : Cert := ⟨98227, 3, [(2, 1, cert_2), (3, 3, cert_3), (17, 1, cert_17), (107, 1, cert_107)]⟩
def cert_98251 : Cert := ⟨98251, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 3, cert_5), (131, 1, cert_131)]⟩
def cert_98257 : Cert := ⟨98257, 10, [(2, 4, cert_2), (3, 1, cert_3), (23, 1, cert_23), (89, 1, cert_89)]⟩
def cert_98269 : Cert := ⟨98269, 2, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (431, 1, cert_431)]⟩
def cert_98297 : Cert := ⟨98297, 3, [(2, 3, cert_2), (11, 1, cert_11), (1117, 1, cert_1117)]⟩
def cert_98299 : Cert := ⟨98299, 2, [(2, 1, cert_2), (3, 2, cert_3), (43, 1, cert_43), (127, 1, cert_127)]⟩
def cert_98317 : Cert := ⟨98317, 6, [(2, 2, cert_2), (3, 2, cert_3), (2731, 1, cert_2731)]⟩
def cert_98321 : Cert := ⟨98321, 3, [(2, 4, cert_2), (5, 1, cert_5), (1229, 1, cert_1229)]⟩
def cert_98323 : Cert := ⟨98323, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2341, 1, cert_2341)]⟩
def cert_98347 : Cert := ⟨98347, 2, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (443, 1, cert_443)]⟩
def cert_98369 : Cert := ⟨98369, 3, [(2, 6, cert_2), (29, 1, cert_29), (53, 1, cert_53)]⟩
def cert_98377 : Cert := ⟨98377, 5, [(2, 3, cert_2), (3, 1, cert_3), (4099, 1, cert_4099)]⟩
def cert_98387 : Cert := ⟨98387, 2, [(2, 1, cert_2), (49193, 1, cert_49193)]⟩
def cert_98389 : Cert := ⟨98389, 2, [(2, 2, cert_2), (3, 3, cert_3), (911, 1, cert_911)]⟩
def cert_98407 : Cert := ⟨98407, 6, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (11, 1, cert_11), (71, 1, cert_71)]⟩
def cert_98411 : Cert := ⟨98411, 2, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (757, 1, cert_757)]⟩
def cert_98429 : Cert := ⟨98429, 2, [(2, 2, cert_2), (11, 1, cert_11), (2237, 1, cert_2237)]⟩
def cert_98443 : Cert := ⟨98443, 2, [(2, 1, cert_2), (3, 3, cert_3), (1823, 1, cert_1823)]⟩
def cert_98453 : Cert := ⟨98453, 2, [(2, 2, cert_2), (151, 1, cert_151), (163, 1, cert_163)]⟩
def cert_98459 : Cert := ⟨98459, 2, [(2, 1, cert_2), (19, 1, cert_19), (2591, 1, cert_2591)]⟩
def cert_98467 : Cert := ⟨98467, 3, [(2, 1, cert_2), (3, 1, cert_3), (16411, 1, cert_16411)]⟩
def cert_98473 : Cert := ⟨98473, 10, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (373, 1, cert_373)]⟩
def cert_98479 : Cert := ⟨98479, 3, [(2, 1, cert_2), (3, 2, cert_3), (5471, 1, cert_5471)]⟩
def cert_98491 : Cert := ⟨98491, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 2, cert_7), (67, 1, cert_67)]⟩
def cert_98533 : Cert := ⟨98533, 2, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (17, 1, cert_17), (23, 1, cert_23)]⟩
def cert_98543 : Cert := ⟨98543, 5, [(2, 1, cert_2), (29, 1, cert_29), (1699, 1, cert_1699)]⟩
def cert_98561 : Cert := ⟨98561, 3, [(2, 8, cert_2), (5, 1, cert_5), (7, 1, cert_7), (11, 1, cert_11)]⟩
def cert_98563 : Cert := ⟨98563, 2, [(2, 1, cert_2), (3, 1, cert_3), (16427, 1, cert_16427)]⟩
def cert_98573 : Cert := ⟨98573, 2, [(2, 2, cert_2), (19, 1, cert_19), (1297, 1, cert_1297)]⟩
def cert_98597 : Cert := ⟨98597, 2, [(2, 2, cert_2), (157, 2, cert_157)]⟩
def cert_98621 : Cert := ⟨98621, 7, [(2, 2, cert_2), (5, 1, cert_5), (4931, 1, cert_4931)]⟩
def cert_98627 : Cert := ⟨98627, 2, [(2, 1, cert_2), (11, 1, cert_11), (4483, 1, cert_4483)]⟩
def cert_98639 : Cert := ⟨98639, 7, [(2, 1, cert_2), (149, 1, cert_149), (331, 1, cert_331)]⟩
def cert_98641 : Cert := ⟨98641, 17, [(2, 4, cert_2), (3, 2, cert_3), (5, 1, cert_5), (137, 1, cert_137)]⟩
def cert_98663 : Cert := ⟨98663, 5, [(2, 1, cert_2), (49331, 1, cert_49331)]⟩
def cert_98669 : Cert := ⟨98669, 2, [(2, 2, cert_2), (17, 1, cert_17), (1451, 1, cert_1451)]⟩
def cert_98689 : Cert := ⟨98689, 7, [(2, 7, cert_2), (3, 1, cert_3), (257, 1, cert_257)]⟩
def cert_98711 : Cert := ⟨98711, 13, [(2, 1, cert_2), (5, 1, cert_5), (9871, 1, cert_9871)]⟩
def cert_98717 : Cert := ⟨98717, 2, [(2, 2, cert_2), (23, 1, cert_23), (29, 1, cert_29), (37, 1, cert_37)]⟩
def cert_98729 : Cert := ⟨98729, 3, [(2, 3, cert_2), (7, 1, cert_7), (41, 1, cert_41), (43, 1, cert_43)]⟩
def cert_98731 : Cert := ⟨98731, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (1097, 1, cert_1097)]⟩
def cert_98737 : Cert := ⟨98737, 5, [(2, 4, cert_2), (3, 1, cert_3), (11, 2, cert_11), (17, 1, cert_17)]⟩
def cert_98779 : Cert := ⟨98779, 2, [(2, 1, cert_2), (3, 1, cert_3), (101, 1, cert_101), (163, 1, cert_163)]⟩
def cert_98801 : Cert := ⟨98801, 3, [(2, 4, cert_2), (5, 2, cert_5), (13, 1, cert_13), (19, 1, cert_19)]⟩
def cert_98807 : Cert := ⟨98807, 5, [(2, 1, cert_2), (127, 1, cert_127), (389, 1, cert_389)]⟩
def cert_98837 : Cert := ⟨98837, 2, [(2, 2, cert_2), (24709, 1, cert_24709)]⟩
def cert_98849 : Cert := ⟨98849, 3, [(2, 5, cert_2), (3089, 1, cert_3089)]⟩
def cert_98867 : Cert := ⟨98867, 2, [(2, 1, cert_2), (49433, 1, cert_49433)]⟩
def cert_98869 : Cert := ⟨98869, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (107, 1, cert_107)]⟩
def cert_98887 : Cert := ⟨98887, 3, [(2, 1, cert_2), (3, 1, cert_3), (16481, 1, cert_16481)]⟩
def cert_98893 : Cert := ⟨98893, 2, [(2, 2, cert_2), (3, 2, cert_3), (41, 1, cert_41), (67, 1, cert_67)]⟩
def cert_98899 : Cert := ⟨98899, 2, [(2, 1, cert_2), (3, 1, cert_3), (53, 1, cert_53), (311, 1, cert_311)]⟩
def cert_98909 : Cert := ⟨98909, 2, [(2, 2, cert_2), (79, 1, cert_79), (313, 1, cert_313)]⟩
def cert_98911 : Cert := ⟨98911, 12, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (157, 1, cert_157)]⟩
def cert_98929 : Cert := ⟨98929, 11, [(2, 4, cert_2), (3, 3, cert_3), (229, 1, cert_229)]⟩
def cert_98939 : Cert := ⟨98939, 2, [(2, 1, cert_2), (7, 1, cert_7), (37, 1, cert_37), (191, 1, cert_191)]⟩
def cert_98947 : Cert := ⟨98947, 3, [(2, 1, cert_2), (3, 2, cert_3), (23, 1, cert_23), (239, 1, cert_239)]⟩
def cert_98953 : Cert := ⟨98953, 10, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (19, 1, cert_19), (31, 1, cert_31)]⟩
def cert_98963 : Cert := ⟨98963, 2, [(2, 1, cert_2), (49481, 1, cert_49481)]⟩
def cert_98981 : Cert := ⟨98981, 3, [(2, 2, cert_2), (5, 1, cert_5), (7, 2, cert_7), (101, 1, cert_101)]⟩
def cert_98993 : Cert := ⟨98993, 3, [(2, 4, cert_2), (23, 1, cert_23), (269, 1, cert_269)]⟩
def cert_98999 : Cert := ⟨98999, 19, [(2, 1, cert_2), (49499, 1, cert_49499)]⟩
def cert_99017 : Cert := ⟨99017, 3, [(2, 3, cert_2), (12377, 1, cert_12377)]⟩
def cert_99023 : Cert := ⟨99023, 5, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (643, 1, cert_643)]⟩
def cert_99041 : Cert := ⟨99041, 6, [(2, 5, cert_2), (5, 1, cert_5), (619, 1, cert_619)]⟩
def cert_99053 : Cert := ⟨99053, 2, [(2, 2, cert_2), (24763, 1, cert_24763)]⟩
def cert_99079 : Cert := ⟨99079, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (337, 1, cert_337)]⟩
def cert_99083 : Cert := ⟨99083, 2, [(2, 1, cert_2), (107, 1, cert_107), (463, 1, cert_463)]⟩
def cert_99089 : Cert := ⟨99089, 3, [(2, 4, cert_2), (11, 1, cert_11), (563, 1, cert_563)]⟩
def cert_99103 : Cert := ⟨99103, 3, [(2, 1, cert_2), (3, 1, cert_3), (83, 1, cert_83), (199, 1, cert_199)]⟩
def cert_99109 : Cert := ⟨99109, 6, [(2, 2, cert_2), (3, 2, cert_3), (2753, 1, cert_2753)]⟩
def cert_99119 : Cert := ⟨99119, 11, [(2, 1, cert_2), (49559, 1, cert_49559)]⟩
def cert_99133 : Cert := ⟨99133, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (751, 1, cert_751)]⟩
def cert_99173 : Cert := ⟨99173, 2, [(2, 2, cert_2), (24793, 1, cert_24793)]⟩
def cert_99181 : Cert := ⟨99181, 7, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (19, 1, cert_19), (29, 1, cert_29)]⟩
def cert_99191 : Cert := ⟨99191, 11, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (13, 1, cert_13), (109, 1, cert_109)]⟩
def cert_99223 : Cert := ⟨99223, 3, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (719, 1, cert_719)]⟩
def cert_99251 : Cert := ⟨99251, 10, [(2, 1, cert_2), (5, 3, cert_5), (397, 1, cert_397)]⟩
def cert_99257 : Cert := ⟨99257, 3, [(2, 3, cert_2), (19, 1, cert_19), (653, 1, cert_653)]⟩
def cert_99259 : Cert := ⟨99259, 2, [(2, 1, cert_2), (3, 1, cert_3), (71, 1, cert_71), (233, 1, cert_233)]⟩
def cert_99289 : Cert := ⟨99289, 26, [(2, 3, cert_2), (3, 2, cert_3), (7, 1, cert_7), (197, 1, cert_197)]⟩
def cert_99317 : Cert := ⟨99317, 2, [(2, 2, cert_2), (7, 1, cert_7), (3547, 1, cert_3547)]⟩
def cert_99367 : Cert := ⟨99367, 3, [(2, 1, cert_2), (3, 1, cert_3), (16561, 1, cert_16561)]⟩
def cert_99371 : Cert := ⟨99371, 2, [(2, 1, cert_2), (5, 1, cert_5), (19, 1, cert_19), (523, 1, cert_523)]⟩
def cert_99377 : Cert := ⟨99377, 3, [(2, 4, cert_2), (6211, 1, cert_6211)]⟩
def cert_99391 : Cert := ⟨99391, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (3313, 1, cert_3313)]⟩
def cert_99397 : Cert := ⟨99397, 2, [(2, 2, cert_2), (3, 2, cert_3), (11, 1, cert_11), (251, 1, cert_251)]⟩
def cert_99401 : Cert := ⟨99401, 3, [(2, 3, cert_2), (5, 2, cert_5), (7, 1, cert_7), (71, 1, cert_71)]⟩
def cert_99409 : Cert := ⟨99409, 11, [(2, 4, cert_2), (3, 1, cert_3), (19, 1, cert_19), (109, 1, cert_109)]⟩
def cert_99431 : Cert := ⟨99431, 13, [(2, 1, cert_2), (5, 1, cert_5), (61, 1, cert_61), (163, 1, cert_163)]⟩
def cert_99439 : Cert := ⟨99439, 3, [(2, 1, cert_2), (3, 1, cert_3), (16573, 1, cert_16573)]⟩
def cert_99469 : Cert := ⟨99469, 2, [(2, 2, cert_2), (3, 4, cert_3), (307, 1, cert_307)]⟩
def cert_99487 : Cert := ⟨99487, 3, [(2, 1, cert_2), (3, 2, cert_3), (5527, 1, cert_5527)]⟩
def cert_99497 : Cert := ⟨99497, 3, [(2, 3, cert_2), (12437, 1, cert_12437)]⟩
def cert_99523 : Cert := ⟨99523, 5, [(2, 1, cert_2), (3, 3, cert_3), (19, 1, cert_19), (97, 1, cert_97)]⟩
def cert_99527 : Cert := ⟨99527, 5, [(2, 1, cert_2), (7, 1, cert_7), (7109, 1, cert_7109)]⟩
def cert_99529 : Cert := ⟨99529, 7, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (13, 1, cert_13), (29, 1, cert_29)]⟩
def cert_99551 : Cert := ⟨99551, 7, [(2, 1, cert_2), (5, 2, cert_5), (11, 1, cert_11), (181, 1, cert_181)]⟩
def cert_99559 : Cert := ⟨99559, 3, [(2, 1, cert_2), (3, 2, cert_3), (5531, 1, cert_5531)]⟩
def cert_99563 : Cert := ⟨99563, 2, [(2, 1, cert_2), (67, 1, cert_67), (743, 1, cert_743)]⟩
def cert_99571 : Cert := ⟨99571, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (3319, 1, cert_3319)]⟩
def cert_99581 : Cert := ⟨99581, 2, [(2, 2, cert_2), (5, 1, cert_5), (13, 1, cert_13), (383, 1, cert_383)]⟩
def cert_99607 : Cert := ⟨99607, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (1277, 1, cert_1277)]⟩
def cert_99611 : Cert := ⟨99611, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1423, 1, cert_1423)]⟩
def cert_99623 : Cert := ⟨99623, 5, [(2, 1, cert_2), (49811, 1, cert_49811)]⟩
def cert_99643 : Cert := ⟨99643, 3, [(2, 1, cert_2), (3, 1, cert_3), (16607, 1, cert_16607)]⟩
def cert_99661 : Cert := ⟨99661, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (151, 1, cert_151)]⟩
def cert_99667 : Cert := ⟨99667, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 2, cert_7), (113, 1, cert_113)]⟩
def cert_99679 : Cert := ⟨99679, 6, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (449, 1, cert_449)]⟩
def cert_99689 : Cert := ⟨99689, 3, [(2, 3, cert_2), (17, 1, cert_17), (733, 1, cert_733)]⟩
def cert_99709 : Cert := ⟨99709, 10, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1187, 1, cert_1187)]⟩
def cert_99713 : Cert := ⟨99713, 3, [(2, 7, cert_2), (19, 1, cert_19), (41, 1, cert_41)]⟩
def cert_99721 : Cert := ⟨99721, 11, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (277, 1, cert_277)]⟩
def cert_99761 : Cert := ⟨99761, 3, [(2, 4, cert_2), (5, 1, cert_5), (29, 1, cert_29), (43, 1, cert_43)]⟩
def cert_99787 : Cert := ⟨99787, 2, [(2, 1, cert_2), (3, 1, cert_3), (16631, 1, cert_16631)]⟩
def cert_99793 : Cert := ⟨99793, 5, [(2, 4, cert_2), (3, 4, cert_3), (7, 1, cert_7), (11, 1, cert_11)]⟩
def cert_99817 : Cert := ⟨99817, 5, [(2, 3, cert_2), (3, 1, cert_3), (4159, 1, cert_4159)]⟩
def cert_99823 : Cert := ⟨99823, 21, [(2, 1, cert_2), (3, 1, cert_3), (127, 1, cert_127), (131, 1, cert_131)]⟩
def cert_99829 : Cert := ⟨99829, 2, [(2, 2, cert_2), (3, 2, cert_3), (47, 1, cert_47), (59, 1, cert_59)]⟩
def cert_99833 : Cert := ⟨99833, 3, [(2, 3, cert_2), (12479, 1, cert_12479)]⟩
def cert_99839 : Cert := ⟨99839, 11, [(2, 1, cert_2), (49919, 1, cert_49919)]⟩
def cert_99859 : Cert := ⟨99859, 2, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (17, 1, cert_17), (89, 1, cert_89)]⟩
def cert_99877 : Cert := ⟨99877, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (29, 1, cert_29), (41, 1, cert_41)]⟩
def cert_99881 : Cert := ⟨99881, 6, [(2, 3, cert_2), (5, 1, cert_5), (11, 1, cert_11), (227, 1, cert_227)]⟩
def cert_99901 : Cert := ⟨99901, 2, [(2, 2, cert_2), (3, 3, cert_3), (5, 2, cert_5), (37, 1, cert_37)]⟩
def cert_99907 : Cert := ⟨99907, 2, [(2, 1, cert_2), (3, 1, cert_3), (16651, 1, cert_16651)]⟩
def cert_99929 : Cert := ⟨99929, 3, [(2, 3, cert_2), (12491, 1, cert_12491)]⟩
def cert_99961 : Cert := ⟨99961, 31, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 2, cert_7), (17, 1, cert_17)]⟩
def cert_99971 : Cert := ⟨99971, 2, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (769, 1, cert_769)]⟩
def cert_99989 : Cert := ⟨99989, 2, [(2, 2, cert_2), (7, 1, cert_7), (3571, 1, cert_3571)]⟩
def cert_100003 : Cert := ⟨100003, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2381, 1, cert_2381)]⟩
def cert_100043 : Cert := ⟨100043, 2, [(2, 1, cert_2), (50021, 1, cert_50021)]⟩
def cert_100049 : Cert := ⟨100049, 6, [(2, 4, cert_2), (13, 2, cert_13), (37, 1, cert_37)]⟩
def cert_100057 : Cert := ⟨100057, 10, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (379, 1, cert_379)]⟩
def cert_100069 : Cert := ⟨100069, 10, [(2, 2, cert_2), (3, 1, cert_3), (31, 1, cert_31), (269, 1, cert_269)]⟩
def cert_100103 : Cert := ⟨100103, 5, [(2, 1, cert_2), (50051, 1, cert_50051)]⟩
def cert_100109 : Cert := ⟨100109, 2, [(2, 2, cert_2), (29, 1, cert_29), (863, 1, cert_863)]⟩
def cert_100129 : Cert := ⟨100129, 11, [(2, 5, cert_2), (3, 1, cert_3), (7, 1, cert_7), (149, 1, cert_149)]⟩
def cert_100151 : Cert := ⟨100151, 7, [(2, 1, cert_2), (5, 2, cert_5), (2003, 1, cert_2003)]⟩
def cert_100169 : Cert := ⟨100169, 3, [(2, 3, cert_2), (19, 1, cert_19), (659, 1, cert_659)]⟩
def cert_100183 : Cert := ⟨100183, 3, [(2, 1, cert_2), (3, 1, cert_3), (59, 1, cert_59), (283, 1, cert_283)]⟩
def cert_100189 : Cert := ⟨100189, 2, [(2, 2, cert_2), (3, 2, cert_3), (11, 2, cert_11), (23, 1, cert_23)]⟩
def cert_100193 : Cert := ⟨100193, 3, [(2, 5, cert_2), (31, 1, cert_31), (101, 1, cert_101)]⟩
def cert_100207 : Cert := ⟨100207, 3, [(2, 1, cert_2), (3, 2, cert_3), (19, 1, cert_19), (293, 1, cert_293)]⟩
def cert_100213 : Cert := ⟨100213, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1193, 1, cert_1193)]⟩
def cert_100237 : Cert := ⟨100237, 5, [(2, 2, cert_2), (3, 1, cert_3), (8353, 1, cert_8353)]⟩
def cert_100267 : Cert := ⟨100267, 5, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (983, 1, cert_983)]⟩
def cert_100279 : Cert := ⟨100279, 3, [(2, 1, cert_2), (3, 4, cert_3), (619, 1, cert_619)]⟩
def cert_100291 : Cert := ⟨100291, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (3343, 1, cert_3343)]⟩
def cert_100297 : Cert := ⟨100297, 13, [(2, 3, cert_2), (3, 2, cert_3), (7, 1, cert_7), (199, 1, cert_199)]⟩
def cert_100313 : Cert := ⟨100313, 3, [(2, 3, cert_2), (12539, 1, cert_12539)]⟩
def cert_100333 : Cert := ⟨100333, 2, [(2, 2, cert_2), (3, 3, cert_3), (929, 1, cert_929)]⟩
def cert_100357 : Cert := ⟨100357, 2, [(2, 2, cert_2), (3, 1, cert_3), (8363, 1, cert_8363)]⟩
def cert_100361 : Cert := ⟨100361, 3, [(2, 3, cert_2), (5, 1, cert_5), (13, 1, cert_13), (193, 1, cert_193)]⟩
def cert_100363 : Cert := ⟨100363, 2, [(2, 1, cert_2), (3, 1, cert_3), (43, 1, cert_43), (389, 1, cert_389)]⟩
def cert_100379 : Cert := ⟨100379, 2, [(2, 1, cert_2), (31, 1, cert_31), (1619, 1, cert_1619)]⟩
def cert_100393 : Cert := ⟨100393, 5, [(2, 3, cert_2), (3, 1, cert_3), (47, 1, cert_47), (89, 1, cert_89)]⟩
def cert_100403 : Cert := ⟨100403, 2, [(2, 1, cert_2), (17, 1, cert_17), (2953, 1, cert_2953)]⟩
def cert_100411 : Cert := ⟨100411, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (3347, 1, cert_3347)]⟩
def cert_100417 : Cert := ⟨100417, 5, [(2, 6, cert_2), (3, 1, cert_3), (523, 1, cert_523)]⟩
def cert_100469 : Cert := ⟨100469, 2, [(2, 2, cert_2), (25117, 1, cert_25117)]⟩
def cert_100483 : Cert := ⟨100483, 3, [(2, 1, cert_2), (3, 1, cert_3), (16747, 1, cert_16747)]⟩
def cert_100501 : Cert := ⟨100501, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 3, cert_5), (67, 1, cert_67)]⟩
def cert_100517 : Cert := ⟨100517, 2, [(2, 2, cert_2), (13, 1, cert_13), (1933, 1, cert_1933)]⟩
def cert_100519 : Cert := ⟨100519, 6, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (1523, 1, cert_1523)]⟩
def cert_100523 : Cert := ⟨100523, 2, [(2, 1, cert_2), (50261, 1, cert_50261)]⟩
def cert_100537 : Cert := ⟨100537, 7, [(2, 3, cert_2), (3, 1, cert_3), (59, 1, cert_59), (71, 1, cert_71)]⟩
def cert_100547 : Cert := ⟨100547, 2, [(2, 1, cert_2), (50273, 1, cert_50273)]⟩
def cert_100549 : Cert := ⟨100549, 2, [(2, 2, cert_2), (3, 3, cert_3), (7, 2, cert_7), (19, 1, cert_19)]⟩
def cert_100559 : Cert := ⟨100559, 7, [(2, 1, cert_2), (137, 1, cert_137), (367, 1, cert_367)]⟩
def cert_100591 : Cert := ⟨100591, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (479, 1, cert_479)]⟩
def cert_100609 : Cert := ⟨100609, 7, [(2, 8, cert_2), (3, 1, cert_3), (131, 1, cert_131)]⟩
def cert_100613 : Cert := ⟨100613, 2, [(2, 2, cert_2), (25153, 1, cert_25153)]⟩
def cert_100669 : Cert := ⟨100669, 6, [(2, 2, cert_2), (3, 1, cert_3), (8389, 1, cert_8389)]⟩
def cert_100673 : Cert := ⟨100673, 3, [(2, 6, cert_2), (11, 2, cert_11), (13, 1, cert_13)]⟩
def cert_100699 : Cert := ⟨100699, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (1291, 1, cert_1291)]⟩
def cert_100703 : Cert := ⟨100703, 5, [(2, 1, cert_2), (7, 1, cert_7), (7193, 1, cert_7193)]⟩
def cert_100741 : Cert := ⟨100741, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (73, 1, cert_73)]⟩
def cert_100787 : Cert := ⟨100787, 2, [(2, 1, cert_2), (7, 1, cert_7), (23, 1, cert_23), (313, 1, cert_313)]⟩
def cert_100799 : Cert := ⟨100799, 17, [(2, 1, cert_2), (101, 1, cert_101), (499, 1, cert_499)]⟩
def cert_100801 : Cert := ⟨100801, 11, [(2, 6, cert_2), (3, 2, cert_3), (5, 2, cert_5), (7, 1, cert_7)]⟩
def cert_100811 : Cert := ⟨100811, 2, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (593, 1, cert_593)]⟩
def cert_100823 : Cert := ⟨100823, 5, [(2, 1, cert_2), (50411, 1, cert_50411)]⟩
def cert_100829 : Cert := ⟨100829, 2, [(2, 2, cert_2), (7, 1, cert_7), (13, 1, cert_13), (277, 1, cert_277)]⟩
def cert_100907 : Cert := ⟨100907, 2, [(2, 1, cert_2), (13, 1, cert_13), (3881, 1, cert_3881)]⟩
def cert_100913 : Cert := ⟨100913, 3, [(2, 4, cert_2), (7, 1, cert_7), (17, 1, cert_17), (53, 1, cert_53)]⟩
def cert_100927 : Cert := ⟨100927, 3, [(2, 1, cert_2), (3, 4, cert_3), (7, 1, cert_7), (89, 1, cert_89)]⟩
def cert_100931 : Cert := ⟨100931, 2, [(2, 1, cert_2), (5, 1, cert_5), (10093, 1, cert_10093)]⟩
def cert_100937 : Cert := ⟨100937, 3, [(2, 3, cert_2), (11, 1, cert_11), (31, 1, cert_31), (37, 1, cert_37)]⟩
def cert_100957 : Cert := ⟨100957, 2, [(2, 2, cert_2), (3, 1, cert_3), (47, 1, cert_47), (179, 1, cert_179)]⟩
def cert_100987 : Cert := ⟨100987, 2, [(2, 1, cert_2), (3, 1, cert_3), (16831, 1, cert_16831)]⟩
def cert_100999 : Cert := ⟨100999, 3, [(2, 1, cert_2), (3, 2, cert_3), (31, 1, cert_31), (181, 1, cert_181)]⟩
def cert_101009 : Cert := ⟨101009, 3, [(2, 4, cert_2), (59, 1, cert_59), (107, 1, cert_107)]⟩
def cert_101021 : Cert := ⟨101021, 2, [(2, 2, cert_2), (5, 1, cert_5), (5051, 1, cert_5051)]⟩
def cert_101027 : Cert := ⟨101027, 2, [(2, 1, cert_2), (50513, 1, cert_50513)]⟩
def cert_101051 : Cert := ⟨101051, 2, [(2, 1, cert_2), (5, 2, cert_5), (43, 1, cert_43), (47, 1, cert_47)]⟩
def cert_101063 : Cert := ⟨101063, 7, [(2, 1, cert_2), (13, 3, cert_13), (23, 1, cert_23)]⟩
def cert_101081 : Cert := ⟨101081, 6, [(2, 3, cert_2), (5, 1, cert_5), (7, 1, cert_7), (19, 2, cert_19)]⟩
def cert_101089 : Cert := ⟨101089, 31, [(2, 5, cert_2), (3, 5, cert_3), (13, 1, cert_13)]⟩
def cert_101107 : Cert := ⟨101107, 3, [(2, 1, cert_2), (3, 2, cert_3), (41, 1, cert_41), (137, 1, cert_137)]⟩
def cert_101113 : Cert := ⟨101113, 5, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (383, 1, cert_383)]⟩
def cert_101117 : Cert := ⟨101117, 2, [(2, 2, cert_2), (17, 1, cert_17), (1487, 1, cert_1487)]⟩
def cert_101141 : Cert := ⟨101141, 3, [(2, 2, cert_2), (5, 1, cert_5), (13, 1, cert_13), (389, 1, cert_389)]⟩
def cert_101159 : Cert := ⟨101159, 7, [(2, 1, cert_2), (37, 1, cert_37), (1367, 1, cert_1367)]⟩
def cert_101173 : Cert := ⟨101173, 2, [(2, 2, cert_2), (3, 1, cert_3), (8431, 1, cert_8431)]⟩
def cert_101183 : Cert := ⟨101183, 5, [(2, 1, cert_2), (50591, 1, cert_50591)]⟩
def cert_101197 : Cert := ⟨101197, 2, [(2, 2, cert_2), (3, 3, cert_3), (937, 1, cert_937)]⟩
def cert_101203 : Cert := ⟨101203, 7, [(2, 1, cert_2), (3, 1, cert_3), (101, 1, cert_101), (167, 1, cert_167)]⟩
def cert_101207 : Cert := ⟨101207, 5, [(2, 1, cert_2), (7, 1, cert_7), (7229, 1, cert_7229)]⟩
def cert_101209 : Cert := ⟨101209, 7, [(2, 3, cert_2), (3, 1, cert_3), (4217, 1, cert_4217)]⟩
def cert_101267 : Cert := ⟨101267, 2, [(2, 1, cert_2), (11, 1, cert_11), (4603, 1, cert_4603)]⟩
def cert_101273 : Cert := ⟨101273, 3, [(2, 3, cert_2), (12659, 1, cert_12659)]⟩
def cert_101279 : Cert := ⟨101279, 17, [(2, 1, cert_2), (79, 1, cert_79), (641, 1, cert_641)]⟩
def cert_101281 : Cert := ⟨101281, 14, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (211, 1, cert_211)]⟩
def cert_101287 : Cert := ⟨101287, 3, [(2, 1, cert_2), (3, 2, cert_3), (17, 1, cert_17), (331, 1, cert_331)]⟩
def cert_101293 : Cert := ⟨101293, 2, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (367, 1, cert_367)]⟩
def cert_101323 : Cert := ⟨101323, 2, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (433, 1, cert_433)]⟩
def cert_101333 : Cert := ⟨101333, 2, [(2, 2, cert_2), (7, 2, cert_7), (11, 1, cert_11), (47, 1, cert_47)]⟩
def cert_101341 : Cert := ⟨101341, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (563, 1, cert_563)]⟩
def cert_101347 : Cert := ⟨101347, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (19, 1, cert_19), (127, 1, cert_127)]⟩
def cert_101359 : Cert := ⟨101359, 3, [(2, 1, cert_2), (3, 3, cert_3), (1877, 1, cert_1877)]⟩
def cert_101377 : Cert := ⟨101377, 5, [(2, 10, cert_2), (3, 2, cert_3), (11, 1, cert_11)]⟩
def cert_101383 : Cert := ⟨101383, 3, [(2, 1, cert_2), (3, 1, cert_3), (61, 1, cert_61), (277, 1, cert_277)]⟩
def cert_101399 : Cert := ⟨101399, 7, [(2, 1, cert_2), (11, 2, cert_11), (419, 1, cert_419)]⟩
def cert_101411 : Cert := ⟨101411, 2, [(2, 1, cert_2), (5, 1, cert_5), (10141, 1, cert_10141)]⟩
def cert_101419 : Cert := ⟨101419, 2, [(2, 1, cert_2), (3, 1, cert_3), (16903, 1, cert_16903)]⟩
def cert_101429 : Cert := ⟨101429, 2, [(2, 2, cert_2), (25357, 1, cert_25357)]⟩
def cert_101449 : Cert := ⟨101449, 11, [(2, 3, cert_2), (3, 2, cert_3), (1409, 1, cert_1409)]⟩
def cert_101467 : Cert := ⟨101467, 2, [(2, 1, cert_2), (3, 3, cert_3), (1879, 1, cert_1879)]⟩
def cert_101477 : Cert := ⟨101477, 2, [(2, 2, cert_2), (23, 1, cert_23), (1103, 1, cert_1103)]⟩
def cert_101483 : Cert := ⟨101483, 2, [(2, 1, cert_2), (50741, 1, cert_50741)]⟩
def cert_101501 : Cert := ⟨101501, 2, [(2, 2, cert_2), (5, 3, cert_5), (7, 1, cert_7), (29, 1, cert_29)]⟩
def cert_101503 : Cert := ⟨101503, 5, [(2, 1, cert_2), (3, 2, cert_3), (5639, 1, cert_5639)]⟩
def cert_101513 : Cert := ⟨101513, 3, [(2, 3, cert_2), (12689, 1, cert_12689)]⟩
def cert_101527 : Cert := ⟨101527, 5, [(2, 1, cert_2), (3, 1, cert_3), (16921, 1, cert_16921)]⟩
def cert_101531 : Cert := ⟨101531, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (13, 1, cert_13), (71, 1, cert_71)]⟩
def cert_101533 : Cert := ⟨101533, 5, [(2, 2, cert_2), (3, 1, cert_3), (8461, 1, cert_8461)]⟩
def cert_101537 : Cert := ⟨101537, 3, [(2, 5, cert_2), (19, 1, cert_19), (167, 1, cert_167)]⟩
def cert_101561 : Cert := ⟨101561, 3, [(2, 3, cert_2), (5, 1, cert_5), (2539, 1, cert_2539)]⟩
def cert_101581 : Cert := ⟨101581, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1693, 1, cert_1693)]⟩
def cert_101599 : Cert := ⟨101599, 11, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (41, 1, cert_41), (59, 1, cert_59)]⟩
def cert_101603 : Cert := ⟨101603, 2, [(2, 1, cert_2), (37, 1, cert_37), (1373, 1, cert_1373)]⟩
def cert_101611 : Cert := ⟨101611, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (1129, 1, cert_1129)]⟩
def cert_101641 : Cert := ⟨101641, 13, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (11, 2, cert_11)]⟩
def cert_101663 : Cert := ⟨101663, 5, [(2, 1, cert_2), (11, 1, cert_11), (4621, 1, cert_4621)]⟩
def cert_101681 : Cert := ⟨101681, 6, [(2, 4, cert_2), (5, 1, cert_5), (31, 1, cert_31), (41, 1, cert_41)]⟩
def cert_101693 : Cert := ⟨101693, 2, [(2, 2, cert_2), (25423, 1, cert_25423)]⟩
def cert_101701 : Cert := ⟨101701, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 2, cert_5), (113, 1, cert_113)]⟩
def cert_101719 : Cert := ⟨101719, 3, [(2, 1, cert_2), (3, 2, cert_3), (5651, 1, cert_5651)]⟩
def cert_101723 : Cert := ⟨101723, 2, [(2, 1, cert_2), (181, 1, cert_181), (281, 1, cert_281)]⟩
def cert_101737 : Cert := ⟨101737, 7, [(2, 3, cert_2), (3, 4, cert_3), (157, 1, cert_157)]⟩
def cert_101741 : Cert := ⟨101741, 2, [(2, 2, cert_2), (5, 1, cert_5), (5087, 1, cert_5087)]⟩
def cert_101789 : Cert := ⟨101789, 2, [(2, 2, cert_2), (25447, 1, cert_25447)]⟩
def cert_101797 : Cert := ⟨101797, 2, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (499, 1, cert_499)]⟩
def cert_101807 : Cert := ⟨101807, 5, [(2, 1, cert_2), (109, 1, cert_109), (467, 1, cert_467)]⟩
def cert_101833 : Cert := ⟨101833, 5, [(2, 3, cert_2), (3, 1, cert_3), (4243, 1, cert_4243)]⟩
def cert_101837 : Cert := ⟨101837, 5, [(2, 2, cert_2), (7, 1, cert_7), (3637, 1, cert_3637)]⟩
def cert_101863 : Cert := ⟨101863, 3, [(2, 1, cert_2), (3, 2, cert_3), (5659, 1, cert_5659)]⟩
def cert_101869 : Cert := ⟨101869, 6, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (653, 1, cert_653)]⟩
def cert_101873 : Cert := ⟨101873, 3, [(2, 4, cert_2), (6367, 1, cert_6367)]⟩
def cert_101879 : Cert := ⟨101879, 7, [(2, 1, cert_2), (7, 1, cert_7), (19, 1, cert_19), (383, 1, cert_383)]⟩
def cert_101891 : Cert := ⟨101891, 2, [(2, 1, cert_2), (5, 1, cert_5), (23, 1, cert_23), (443, 1, cert_443)]⟩
def cert_101917 : Cert := ⟨101917, 5, [(2, 2, cert_2), (3, 2, cert_3), (19, 1, cert_19), (149, 1, cert_149)]⟩
def cert_101921 : Cert := ⟨101921, 11, [(2, 5, cert_2), (5, 1, cert_5), (7, 2, cert_7), (13, 1, cert_13)]⟩
def cert_101929 : Cert := ⟨101929, 17, [(2, 3, cert_2), (3, 1, cert_3), (31, 1, cert_31), (137, 1, cert_137)]⟩
def cert_101939 : Cert := ⟨101939, 2, [(2, 1, cert_2), (50969, 1, cert_50969)]⟩
def cert_101957 : Cert := ⟨101957, 2, [(2, 2, cert_2), (71, 1, cert_71), (359, 1, cert_359)]⟩
def cert_101963 : Cert := ⟨101963, 2, [(2, 1, cert_2), (7, 1, cert_7), (7283, 1, cert_7283)]⟩
def cert_101977 : Cert := ⟨101977, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (607, 1, cert_607)]⟩
def cert_101987 : Cert := ⟨101987, 2, [(2, 1, cert_2), (50993, 1, cert_50993)]⟩
def cert_101999 : Cert := ⟨101999, 7, [(2, 1, cert_2), (13, 1, cert_13), (3923, 1, cert_3923)]⟩
def cert_102001 : Cert := ⟨102001, 31, [(2, 4, cert_2), (3, 1, cert_3), (5, 3, cert_5), (17, 1, cert_17)]⟩
def cert_102013 : Cert := ⟨102013, 5, [(2, 2, cert_2), (3, 1, cert_3), (8501, 1, cert_8501)]⟩
def cert_102019 : Cert := ⟨102019, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (347, 1, cert_347)]⟩
def cert_102023 : Cert := ⟨102023, 5, [(2, 1, cert_2), (29, 1, cert_29), (1759, 1, cert_1759)]⟩
def cert_102031 : Cert := ⟨102031, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (19, 1, cert_19), (179, 1, cert_179)]⟩
def cert_102043 : Cert := ⟨102043, 5, [(2, 1, cert_2), (3, 2, cert_3), (5669, 1, cert_5669)]⟩
def cert_102071 : Cert := ⟨102071, 7, [(2, 1, cert_2), (5, 1, cert_5), (59, 1, cert_59), (173, 1, cert_173)]⟩
def cert_102077 : Cert := ⟨102077, 2, [(2, 2, cert_2), (13, 2, cert_13), (151, 1, cert_151)]⟩
def cert_102079 : Cert := ⟨102079, 3, [(2, 1, cert_2), (3, 2, cert_3), (53, 1, cert_53), (107, 1, cert_107)]⟩
def cert_102101 : Cert := ⟨102101, 2, [(2, 2, cert_2), (5, 2, cert_5), (1021, 1, cert_1021)]⟩
def cert_102103 : Cert := ⟨102103, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_102107 : Cert := ⟨102107, 2, [(2, 1, cert_2), (19, 1, cert_19), (2687, 1, cert_2687)]⟩
def cert_102121 : Cert := ⟨102121, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (37, 1, cert_37)]⟩
def cert_102139 : Cert := ⟨102139, 3, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (587, 1, cert_587)]⟩
def cert_102149 : Cert := ⟨102149, 2, [(2, 2, cert_2), (25537, 1, cert_25537)]⟩
def cert_102161 : Cert := ⟨102161, 6, [(2, 4, cert_2), (5, 1, cert_5), (1277, 1, cert_1277)]⟩
def cert_102181 : Cert := ⟨102181, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (131, 1, cert_131)]⟩
def cert_102191 : Cert := ⟨102191, 11, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (929, 1, cert_929)]⟩
def cert_102203 : Cert := ⟨102203, 2, [(2, 1, cert_2), (137, 1, cert_137), (373, 1, cert_373)]⟩
def cert_102217 : Cert := ⟨102217, 5, [(2, 3, cert_2), (3, 1, cert_3), (4259, 1, cert_4259)]⟩
def cert_102229 : Cert := ⟨102229, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1217, 1, cert_1217)]⟩
def cert_102251 : Cert := ⟨102251, 2, [(2, 1, cert_2), (5, 3, cert_5), (409, 1, cert_409)]⟩
def cert_102253 : Cert := ⟨102253, 2, [(2, 2, cert_2), (3, 1, cert_3), (8521, 1, cert_8521)]⟩
def cert_102259 : Cert := ⟨102259, 3, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (19, 1, cert_19), (23, 1, cert_23)]⟩
def cert_102293 : Cert := ⟨102293, 2, [(2, 2, cert_2), (107, 1, cert_107), (239, 1, cert_239)]⟩
def cert_102299 : Cert := ⟨102299, 2, [(2, 1, cert_2), (7, 1, cert_7), (7307, 1, cert_7307)]⟩
def cert_102301 : Cert := ⟨102301, 7, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (11, 1, cert_11), (31, 1, cert_31)]⟩
def cert_102329 : Cert := ⟨102329, 3, [(2, 3, cert_2), (12791, 1, cert_12791)]⟩
def cert_102337 : Cert := ⟨102337, 5, [(2, 6, cert_2), (3, 1, cert_3), (13, 1, cert_13), (41, 1, cert_41)]⟩
def cert_102359 : Cert := ⟨102359, 11, [(2, 1, cert_2), (61, 1, cert_61), (839, 1, cert_839)]⟩
def cert_102397 : Cert := ⟨102397, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (23, 1, cert_23), (53, 1, cert_53)]⟩
def cert_102407 : Cert := ⟨102407, 5, [(2, 1, cert_2), (51203, 1, cert_51203)]⟩
def cert_102409 : Cert := ⟨102409, 7, [(2, 3, cert_2), (3, 1, cert_3), (17, 1, cert_17), (251, 1, cert_251)]⟩
def cert_102433 : Cert := ⟨102433, 5, [(2, 5, cert_2), (3, 1, cert_3), (11, 1, cert_11), (97, 1, cert_97)]⟩
def cert_102437 : Cert := ⟨102437, 2, [(2, 2, cert_2), (25609, 1, cert_25609)]⟩
def cert_102461 : Cert := ⟨102461, 2, [(2, 2, cert_2), (5, 1, cert_5), (47, 1, cert_47), (109, 1, cert_109)]⟩
def cert_102481 : Cert := ⟨102481, 13, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (61, 1, cert_61)]⟩
def cert_102497 : Cert := ⟨102497, 3, [(2, 5, cert_2), (3203, 1, cert_3203)]⟩
def cert_102499 : Cert := ⟨102499, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (1553, 1, cert_1553)]⟩
def cert_102503 : Cert := ⟨102503, 5, [(2, 1, cert_2), (53, 1, cert_53), (967, 1, cert_967)]⟩
def cert_102523 : Cert := ⟨102523, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2441, 1, cert_2441)]⟩
def cert_102533 : Cert := ⟨102533, 2, [(2, 2, cert_2), (25633, 1, cert_25633)]⟩
def cert_102539 : Cert := ⟨102539, 2, [(2, 1, cert_2), (167, 1, cert_167), (307, 1, cert_307)]⟩
def cert_102547 : Cert := ⟨102547, 2, [(2, 1, cert_2), (3, 5, cert_3), (211, 1, cert_211)]⟩
def cert_102551 : Cert := ⟨102551, 13, [(2, 1, cert_2), (5, 2, cert_5), (7, 1, cert_7), (293, 1, cert_293)]⟩
def cert_102563 : Cert := ⟨102563, 2, [(2, 1, cert_2), (19, 1, cert_19), (2699, 1, cert_2699)]⟩
def cert_102587 : Cert := ⟨102587, 2, [(2, 1, cert_2), (11, 1, cert_11), (4663, 1, cert_4663)]⟩
def cert_102593 : Cert := ⟨102593, 3, [(2, 6, cert_2), (7, 1, cert_7), (229, 1, cert_229)]⟩
def cert_102607 : Cert := ⟨102607, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (349, 1, cert_349)]⟩
def cert_102611 : Cert := ⟨102611, 2, [(2, 1, cert_2), (5, 1, cert_5), (31, 1, cert_31), (331, 1, cert_331)]⟩
def cert_102647 : Cert := ⟨102647, 5, [(2, 1, cert_2), (17, 1, cert_17), (3019, 1, cert_3019)]⟩
theorem prime_88897 : Nat.Prime 88897 := prime_of_valid (c := cert_88897) (by decide)
theorem prime_88919 : Nat.Prime 88919 := prime_of_valid (c := cert_88919) (by decide)
theorem prime_88937 : Nat.Prime 88937 := prime_of_valid (c := cert_88937) (by decide)
theorem prime_88993 : Nat.Prime 88993 := prime_of_valid (c := cert_88993) (by decide)
theorem prime_89003 : Nat.Prime 89003 := prime_of_valid (c := cert_89003) (by decide)
theorem prime_89009 : Nat.Prime 89009 := prime_of_valid (c := cert_89009) (by decide)
theorem prime_89017 : Nat.Prime 89017 := prime_of_valid (c := cert_89017) (by decide)
theorem prime_89021 : Nat.Prime 89021 := prime_of_valid (c := cert_89021) (by decide)
theorem prime_89051 : Nat.Prime 89051 := prime_of_valid (c := cert_89051) (by decide)
theorem prime_89069 : Nat.Prime 89069 := prime_of_valid (c := cert_89069) (by decide)
theorem prime_89071 : Nat.Prime 89071 := prime_of_valid (c := cert_89071) (by decide)
theorem prime_89083 : Nat.Prime 89083 := prime_of_valid (c := cert_89083) (by decide)
theorem prime_89087 : Nat.Prime 89087 := prime_of_valid (c := cert_89087) (by decide)
theorem prime_89101 : Nat.Prime 89101 := prime_of_valid (c := cert_89101) (by decide)
theorem prime_89107 : Nat.Prime 89107 := prime_of_valid (c := cert_89107) (by decide)
theorem prime_89113 : Nat.Prime 89113 := prime_of_valid (c := cert_89113) (by decide)
theorem prime_89119 : Nat.Prime 89119 := prime_of_valid (c := cert_89119) (by decide)
theorem prime_89123 : Nat.Prime 89123 := prime_of_valid (c := cert_89123) (by decide)
theorem prime_89137 : Nat.Prime 89137 := prime_of_valid (c := cert_89137) (by decide)
theorem prime_89153 : Nat.Prime 89153 := prime_of_valid (c := cert_89153) (by decide)
theorem prime_89189 : Nat.Prime 89189 := prime_of_valid (c := cert_89189) (by decide)
theorem prime_89203 : Nat.Prime 89203 := prime_of_valid (c := cert_89203) (by decide)
theorem prime_89209 : Nat.Prime 89209 := prime_of_valid (c := cert_89209) (by decide)
theorem prime_89213 : Nat.Prime 89213 := prime_of_valid (c := cert_89213) (by decide)
theorem prime_89227 : Nat.Prime 89227 := prime_of_valid (c := cert_89227) (by decide)
theorem prime_89231 : Nat.Prime 89231 := prime_of_valid (c := cert_89231) (by decide)
theorem prime_89261 : Nat.Prime 89261 := prime_of_valid (c := cert_89261) (by decide)
theorem prime_89269 : Nat.Prime 89269 := prime_of_valid (c := cert_89269) (by decide)
theorem prime_89273 : Nat.Prime 89273 := prime_of_valid (c := cert_89273) (by decide)
theorem prime_89293 : Nat.Prime 89293 := prime_of_valid (c := cert_89293) (by decide)
theorem prime_89303 : Nat.Prime 89303 := prime_of_valid (c := cert_89303) (by decide)
theorem prime_89317 : Nat.Prime 89317 := prime_of_valid (c := cert_89317) (by decide)
theorem prime_89363 : Nat.Prime 89363 := prime_of_valid (c := cert_89363) (by decide)
theorem prime_89371 : Nat.Prime 89371 := prime_of_valid (c := cert_89371) (by decide)
theorem prime_89381 : Nat.Prime 89381 := prime_of_valid (c := cert_89381) (by decide)
theorem prime_89387 : Nat.Prime 89387 := prime_of_valid (c := cert_89387) (by decide)
theorem prime_89399 : Nat.Prime 89399 := prime_of_valid (c := cert_89399) (by decide)
theorem prime_89413 : Nat.Prime 89413 := prime_of_valid (c := cert_89413) (by decide)
theorem prime_89417 : Nat.Prime 89417 := prime_of_valid (c := cert_89417) (by decide)
theorem prime_89443 : Nat.Prime 89443 := prime_of_valid (c := cert_89443) (by decide)
theorem prime_89449 : Nat.Prime 89449 := prime_of_valid (c := cert_89449) (by decide)
theorem prime_89459 : Nat.Prime 89459 := prime_of_valid (c := cert_89459) (by decide)
theorem prime_89477 : Nat.Prime 89477 := prime_of_valid (c := cert_89477) (by decide)
theorem prime_89491 : Nat.Prime 89491 := prime_of_valid (c := cert_89491) (by decide)
theorem prime_89501 : Nat.Prime 89501 := prime_of_valid (c := cert_89501) (by decide)
theorem prime_89513 : Nat.Prime 89513 := prime_of_valid (c := cert_89513) (by decide)
theorem prime_89519 : Nat.Prime 89519 := prime_of_valid (c := cert_89519) (by decide)
theorem prime_89521 : Nat.Prime 89521 := prime_of_valid (c := cert_89521) (by decide)
theorem prime_89527 : Nat.Prime 89527 := prime_of_valid (c := cert_89527) (by decide)
theorem prime_89533 : Nat.Prime 89533 := prime_of_valid (c := cert_89533) (by decide)
theorem prime_89561 : Nat.Prime 89561 := prime_of_valid (c := cert_89561) (by decide)
theorem prime_89563 : Nat.Prime 89563 := prime_of_valid (c := cert_89563) (by decide)
theorem prime_89567 : Nat.Prime 89567 := prime_of_valid (c := cert_89567) (by decide)
theorem prime_89591 : Nat.Prime 89591 := prime_of_valid (c := cert_89591) (by decide)
theorem prime_89597 : Nat.Prime 89597 := prime_of_valid (c := cert_89597) (by decide)
theorem prime_89599 : Nat.Prime 89599 := prime_of_valid (c := cert_89599) (by decide)
theorem prime_89603 : Nat.Prime 89603 := prime_of_valid (c := cert_89603) (by decide)
theorem prime_89611 : Nat.Prime 89611 := prime_of_valid (c := cert_89611) (by decide)
theorem prime_89627 : Nat.Prime 89627 := prime_of_valid (c := cert_89627) (by decide)
theorem prime_89633 : Nat.Prime 89633 := prime_of_valid (c := cert_89633) (by decide)
theorem prime_89653 : Nat.Prime 89653 := prime_of_valid (c := cert_89653) (by decide)
theorem prime_89657 : Nat.Prime 89657 := prime_of_valid (c := cert_89657) (by decide)
theorem prime_89659 : Nat.Prime 89659 := prime_of_valid (c := cert_89659) (by decide)
theorem prime_89669 : Nat.Prime 89669 := prime_of_valid (c := cert_89669) (by decide)
theorem prime_89671 : Nat.Prime 89671 := prime_of_valid (c := cert_89671) (by decide)
theorem prime_89681 : Nat.Prime 89681 := prime_of_valid (c := cert_89681) (by decide)
theorem prime_89689 : Nat.Prime 89689 := prime_of_valid (c := cert_89689) (by decide)
theorem prime_89753 : Nat.Prime 89753 := prime_of_valid (c := cert_89753) (by decide)
theorem prime_89759 : Nat.Prime 89759 := prime_of_valid (c := cert_89759) (by decide)
theorem prime_89767 : Nat.Prime 89767 := prime_of_valid (c := cert_89767) (by decide)
theorem prime_89783 : Nat.Prime 89783 := prime_of_valid (c := cert_89783) (by decide)
theorem prime_89797 : Nat.Prime 89797 := prime_of_valid (c := cert_89797) (by decide)
theorem prime_89809 : Nat.Prime 89809 := prime_of_valid (c := cert_89809) (by decide)
theorem prime_89819 : Nat.Prime 89819 := prime_of_valid (c := cert_89819) (by decide)
theorem prime_89821 : Nat.Prime 89821 := prime_of_valid (c := cert_89821) (by decide)
theorem prime_89833 : Nat.Prime 89833 := prime_of_valid (c := cert_89833) (by decide)
theorem prime_89839 : Nat.Prime 89839 := prime_of_valid (c := cert_89839) (by decide)
theorem prime_89867 : Nat.Prime 89867 := prime_of_valid (c := cert_89867) (by decide)
theorem prime_89891 : Nat.Prime 89891 := prime_of_valid (c := cert_89891) (by decide)
theorem prime_89897 : Nat.Prime 89897 := prime_of_valid (c := cert_89897) (by decide)
theorem prime_89899 : Nat.Prime 89899 := prime_of_valid (c := cert_89899) (by decide)
theorem prime_89909 : Nat.Prime 89909 := prime_of_valid (c := cert_89909) (by decide)
theorem prime_89917 : Nat.Prime 89917 := prime_of_valid (c := cert_89917) (by decide)
theorem prime_89923 : Nat.Prime 89923 := prime_of_valid (c := cert_89923) (by decide)
theorem prime_89939 : Nat.Prime 89939 := prime_of_valid (c := cert_89939) (by decide)
theorem prime_89959 : Nat.Prime 89959 := prime_of_valid (c := cert_89959) (by decide)
theorem prime_89963 : Nat.Prime 89963 := prime_of_valid (c := cert_89963) (by decide)
theorem prime_89977 : Nat.Prime 89977 := prime_of_valid (c := cert_89977) (by decide)
theorem prime_89983 : Nat.Prime 89983 := prime_of_valid (c := cert_89983) (by decide)
theorem prime_89989 : Nat.Prime 89989 := prime_of_valid (c := cert_89989) (by decide)
theorem prime_90001 : Nat.Prime 90001 := prime_of_valid (c := cert_90001) (by decide)
theorem prime_90007 : Nat.Prime 90007 := prime_of_valid (c := cert_90007) (by decide)
theorem prime_90011 : Nat.Prime 90011 := prime_of_valid (c := cert_90011) (by decide)
theorem prime_90017 : Nat.Prime 90017 := prime_of_valid (c := cert_90017) (by decide)
theorem prime_90019 : Nat.Prime 90019 := prime_of_valid (c := cert_90019) (by decide)
theorem prime_90023 : Nat.Prime 90023 := prime_of_valid (c := cert_90023) (by decide)
theorem prime_90031 : Nat.Prime 90031 := prime_of_valid (c := cert_90031) (by decide)
theorem prime_90059 : Nat.Prime 90059 := prime_of_valid (c := cert_90059) (by decide)
theorem prime_90067 : Nat.Prime 90067 := prime_of_valid (c := cert_90067) (by decide)
theorem prime_90071 : Nat.Prime 90071 := prime_of_valid (c := cert_90071) (by decide)
theorem prime_90073 : Nat.Prime 90073 := prime_of_valid (c := cert_90073) (by decide)
theorem prime_90089 : Nat.Prime 90089 := prime_of_valid (c := cert_90089) (by decide)
theorem prime_90107 : Nat.Prime 90107 := prime_of_valid (c := cert_90107) (by decide)
theorem prime_90121 : Nat.Prime 90121 := prime_of_valid (c := cert_90121) (by decide)
theorem prime_90127 : Nat.Prime 90127 := prime_of_valid (c := cert_90127) (by decide)
theorem prime_90149 : Nat.Prime 90149 := prime_of_valid (c := cert_90149) (by decide)
theorem prime_90163 : Nat.Prime 90163 := prime_of_valid (c := cert_90163) (by decide)
theorem prime_90173 : Nat.Prime 90173 := prime_of_valid (c := cert_90173) (by decide)
theorem prime_90187 : Nat.Prime 90187 := prime_of_valid (c := cert_90187) (by decide)
theorem prime_90191 : Nat.Prime 90191 := prime_of_valid (c := cert_90191) (by decide)
theorem prime_90197 : Nat.Prime 90197 := prime_of_valid (c := cert_90197) (by decide)
theorem prime_90203 : Nat.Prime 90203 := prime_of_valid (c := cert_90203) (by decide)
theorem prime_90217 : Nat.Prime 90217 := prime_of_valid (c := cert_90217) (by decide)
theorem prime_90227 : Nat.Prime 90227 := prime_of_valid (c := cert_90227) (by decide)
theorem prime_90239 : Nat.Prime 90239 := prime_of_valid (c := cert_90239) (by decide)
theorem prime_90247 : Nat.Prime 90247 := prime_of_valid (c := cert_90247) (by decide)
theorem prime_90263 : Nat.Prime 90263 := prime_of_valid (c := cert_90263) (by decide)
theorem prime_90271 : Nat.Prime 90271 := prime_of_valid (c := cert_90271) (by decide)
theorem prime_90281 : Nat.Prime 90281 := prime_of_valid (c := cert_90281) (by decide)
theorem prime_90289 : Nat.Prime 90289 := prime_of_valid (c := cert_90289) (by decide)
theorem prime_90359 : Nat.Prime 90359 := prime_of_valid (c := cert_90359) (by decide)
theorem prime_90371 : Nat.Prime 90371 := prime_of_valid (c := cert_90371) (by decide)
theorem prime_90373 : Nat.Prime 90373 := prime_of_valid (c := cert_90373) (by decide)
theorem prime_90379 : Nat.Prime 90379 := prime_of_valid (c := cert_90379) (by decide)
theorem prime_90401 : Nat.Prime 90401 := prime_of_valid (c := cert_90401) (by decide)
theorem prime_90403 : Nat.Prime 90403 := prime_of_valid (c := cert_90403) (by decide)
theorem prime_90407 : Nat.Prime 90407 := prime_of_valid (c := cert_90407) (by decide)
theorem prime_90439 : Nat.Prime 90439 := prime_of_valid (c := cert_90439) (by decide)
theorem prime_90473 : Nat.Prime 90473 := prime_of_valid (c := cert_90473) (by decide)
theorem prime_90481 : Nat.Prime 90481 := prime_of_valid (c := cert_90481) (by decide)
theorem prime_90499 : Nat.Prime 90499 := prime_of_valid (c := cert_90499) (by decide)
theorem prime_90511 : Nat.Prime 90511 := prime_of_valid (c := cert_90511) (by decide)
theorem prime_90523 : Nat.Prime 90523 := prime_of_valid (c := cert_90523) (by decide)
theorem prime_90529 : Nat.Prime 90529 := prime_of_valid (c := cert_90529) (by decide)
theorem prime_90583 : Nat.Prime 90583 := prime_of_valid (c := cert_90583) (by decide)
theorem prime_90617 : Nat.Prime 90617 := prime_of_valid (c := cert_90617) (by decide)
theorem prime_90631 : Nat.Prime 90631 := prime_of_valid (c := cert_90631) (by decide)
theorem prime_90641 : Nat.Prime 90641 := prime_of_valid (c := cert_90641) (by decide)
theorem prime_90659 : Nat.Prime 90659 := prime_of_valid (c := cert_90659) (by decide)
theorem prime_90677 : Nat.Prime 90677 := prime_of_valid (c := cert_90677) (by decide)
theorem prime_90697 : Nat.Prime 90697 := prime_of_valid (c := cert_90697) (by decide)
theorem prime_90731 : Nat.Prime 90731 := prime_of_valid (c := cert_90731) (by decide)
theorem prime_90749 : Nat.Prime 90749 := prime_of_valid (c := cert_90749) (by decide)
theorem prime_90787 : Nat.Prime 90787 := prime_of_valid (c := cert_90787) (by decide)
theorem prime_90793 : Nat.Prime 90793 := prime_of_valid (c := cert_90793) (by decide)
theorem prime_90821 : Nat.Prime 90821 := prime_of_valid (c := cert_90821) (by decide)
theorem prime_90833 : Nat.Prime 90833 := prime_of_valid (c := cert_90833) (by decide)
theorem prime_90841 : Nat.Prime 90841 := prime_of_valid (c := cert_90841) (by decide)
theorem prime_90847 : Nat.Prime 90847 := prime_of_valid (c := cert_90847) (by decide)
theorem prime_90863 : Nat.Prime 90863 := prime_of_valid (c := cert_90863) (by decide)
theorem prime_90887 : Nat.Prime 90887 := prime_of_valid (c := cert_90887) (by decide)
theorem prime_90901 : Nat.Prime 90901 := prime_of_valid (c := cert_90901) (by decide)
theorem prime_90907 : Nat.Prime 90907 := prime_of_valid (c := cert_90907) (by decide)
theorem prime_90911 : Nat.Prime 90911 := prime_of_valid (c := cert_90911) (by decide)
theorem prime_90931 : Nat.Prime 90931 := prime_of_valid (c := cert_90931) (by decide)
theorem prime_90947 : Nat.Prime 90947 := prime_of_valid (c := cert_90947) (by decide)
theorem prime_90971 : Nat.Prime 90971 := prime_of_valid (c := cert_90971) (by decide)
theorem prime_90977 : Nat.Prime 90977 := prime_of_valid (c := cert_90977) (by decide)
theorem prime_90989 : Nat.Prime 90989 := prime_of_valid (c := cert_90989) (by decide)
theorem prime_90997 : Nat.Prime 90997 := prime_of_valid (c := cert_90997) (by decide)
theorem prime_91019 : Nat.Prime 91019 := prime_of_valid (c := cert_91019) (by decide)
theorem prime_91033 : Nat.Prime 91033 := prime_of_valid (c := cert_91033) (by decide)
theorem prime_91079 : Nat.Prime 91079 := prime_of_valid (c := cert_91079) (by decide)
theorem prime_91081 : Nat.Prime 91081 := prime_of_valid (c := cert_91081) (by decide)
theorem prime_91097 : Nat.Prime 91097 := prime_of_valid (c := cert_91097) (by decide)
theorem prime_91099 : Nat.Prime 91099 := prime_of_valid (c := cert_91099) (by decide)
theorem prime_91121 : Nat.Prime 91121 := prime_of_valid (c := cert_91121) (by decide)
theorem prime_91127 : Nat.Prime 91127 := prime_of_valid (c := cert_91127) (by decide)
theorem prime_91129 : Nat.Prime 91129 := prime_of_valid (c := cert_91129) (by decide)
theorem prime_91139 : Nat.Prime 91139 := prime_of_valid (c := cert_91139) (by decide)
theorem prime_91141 : Nat.Prime 91141 := prime_of_valid (c := cert_91141) (by decide)
theorem prime_91151 : Nat.Prime 91151 := prime_of_valid (c := cert_91151) (by decide)
theorem prime_91153 : Nat.Prime 91153 := prime_of_valid (c := cert_91153) (by decide)
theorem prime_91159 : Nat.Prime 91159 := prime_of_valid (c := cert_91159) (by decide)
theorem prime_91163 : Nat.Prime 91163 := prime_of_valid (c := cert_91163) (by decide)
theorem prime_91183 : Nat.Prime 91183 := prime_of_valid (c := cert_91183) (by decide)
theorem prime_91193 : Nat.Prime 91193 := prime_of_valid (c := cert_91193) (by decide)
theorem prime_91199 : Nat.Prime 91199 := prime_of_valid (c := cert_91199) (by decide)
theorem prime_91229 : Nat.Prime 91229 := prime_of_valid (c := cert_91229) (by decide)
theorem prime_91237 : Nat.Prime 91237 := prime_of_valid (c := cert_91237) (by decide)
theorem prime_91243 : Nat.Prime 91243 := prime_of_valid (c := cert_91243) (by decide)
theorem prime_91249 : Nat.Prime 91249 := prime_of_valid (c := cert_91249) (by decide)
theorem prime_91283 : Nat.Prime 91283 := prime_of_valid (c := cert_91283) (by decide)
theorem prime_91291 : Nat.Prime 91291 := prime_of_valid (c := cert_91291) (by decide)
theorem prime_91297 : Nat.Prime 91297 := prime_of_valid (c := cert_91297) (by decide)
theorem prime_91303 : Nat.Prime 91303 := prime_of_valid (c := cert_91303) (by decide)
theorem prime_91331 : Nat.Prime 91331 := prime_of_valid (c := cert_91331) (by decide)
theorem prime_91367 : Nat.Prime 91367 := prime_of_valid (c := cert_91367) (by decide)
theorem prime_91369 : Nat.Prime 91369 := prime_of_valid (c := cert_91369) (by decide)
theorem prime_91373 : Nat.Prime 91373 := prime_of_valid (c := cert_91373) (by decide)
theorem prime_91381 : Nat.Prime 91381 := prime_of_valid (c := cert_91381) (by decide)
theorem prime_91397 : Nat.Prime 91397 := prime_of_valid (c := cert_91397) (by decide)
theorem prime_91433 : Nat.Prime 91433 := prime_of_valid (c := cert_91433) (by decide)
theorem prime_91453 : Nat.Prime 91453 := prime_of_valid (c := cert_91453) (by decide)
theorem prime_91457 : Nat.Prime 91457 := prime_of_valid (c := cert_91457) (by decide)
theorem prime_91459 : Nat.Prime 91459 := prime_of_valid (c := cert_91459) (by decide)
theorem prime_91463 : Nat.Prime 91463 := prime_of_valid (c := cert_91463) (by decide)
theorem prime_91493 : Nat.Prime 91493 := prime_of_valid (c := cert_91493) (by decide)
theorem prime_91499 : Nat.Prime 91499 := prime_of_valid (c := cert_91499) (by decide)
theorem prime_91513 : Nat.Prime 91513 := prime_of_valid (c := cert_91513) (by decide)
theorem prime_91529 : Nat.Prime 91529 := prime_of_valid (c := cert_91529) (by decide)
theorem prime_91541 : Nat.Prime 91541 := prime_of_valid (c := cert_91541) (by decide)
theorem prime_91573 : Nat.Prime 91573 := prime_of_valid (c := cert_91573) (by decide)
theorem prime_91577 : Nat.Prime 91577 := prime_of_valid (c := cert_91577) (by decide)
theorem prime_91583 : Nat.Prime 91583 := prime_of_valid (c := cert_91583) (by decide)
theorem prime_91591 : Nat.Prime 91591 := prime_of_valid (c := cert_91591) (by decide)
theorem prime_91621 : Nat.Prime 91621 := prime_of_valid (c := cert_91621) (by decide)
theorem prime_91631 : Nat.Prime 91631 := prime_of_valid (c := cert_91631) (by decide)
theorem prime_91639 : Nat.Prime 91639 := prime_of_valid (c := cert_91639) (by decide)
theorem prime_91691 : Nat.Prime 91691 := prime_of_valid (c := cert_91691) (by decide)
theorem prime_91703 : Nat.Prime 91703 := prime_of_valid (c := cert_91703) (by decide)
theorem prime_91711 : Nat.Prime 91711 := prime_of_valid (c := cert_91711) (by decide)
theorem prime_91733 : Nat.Prime 91733 := prime_of_valid (c := cert_91733) (by decide)
theorem prime_91753 : Nat.Prime 91753 := prime_of_valid (c := cert_91753) (by decide)
theorem prime_91757 : Nat.Prime 91757 := prime_of_valid (c := cert_91757) (by decide)
theorem prime_91771 : Nat.Prime 91771 := prime_of_valid (c := cert_91771) (by decide)
theorem prime_91781 : Nat.Prime 91781 := prime_of_valid (c := cert_91781) (by decide)
theorem prime_91801 : Nat.Prime 91801 := prime_of_valid (c := cert_91801) (by decide)
theorem prime_91807 : Nat.Prime 91807 := prime_of_valid (c := cert_91807) (by decide)
theorem prime_91811 : Nat.Prime 91811 := prime_of_valid (c := cert_91811) (by decide)
theorem prime_91813 : Nat.Prime 91813 := prime_of_valid (c := cert_91813) (by decide)
theorem prime_91823 : Nat.Prime 91823 := prime_of_valid (c := cert_91823) (by decide)
theorem prime_91837 : Nat.Prime 91837 := prime_of_valid (c := cert_91837) (by decide)
theorem prime_91841 : Nat.Prime 91841 := prime_of_valid (c := cert_91841) (by decide)
theorem prime_91867 : Nat.Prime 91867 := prime_of_valid (c := cert_91867) (by decide)
theorem prime_91873 : Nat.Prime 91873 := prime_of_valid (c := cert_91873) (by decide)
theorem prime_91909 : Nat.Prime 91909 := prime_of_valid (c := cert_91909) (by decide)
theorem prime_91939 : Nat.Prime 91939 := prime_of_valid (c := cert_91939) (by decide)
theorem prime_91943 : Nat.Prime 91943 := prime_of_valid (c := cert_91943) (by decide)
theorem prime_91951 : Nat.Prime 91951 := prime_of_valid (c := cert_91951) (by decide)
theorem prime_91957 : Nat.Prime 91957 := prime_of_valid (c := cert_91957) (by decide)
theorem prime_91961 : Nat.Prime 91961 := prime_of_valid (c := cert_91961) (by decide)
theorem prime_91967 : Nat.Prime 91967 := prime_of_valid (c := cert_91967) (by decide)
theorem prime_91969 : Nat.Prime 91969 := prime_of_valid (c := cert_91969) (by decide)
theorem prime_92003 : Nat.Prime 92003 := prime_of_valid (c := cert_92003) (by decide)
theorem prime_92009 : Nat.Prime 92009 := prime_of_valid (c := cert_92009) (by decide)
theorem prime_92041 : Nat.Prime 92041 := prime_of_valid (c := cert_92041) (by decide)
theorem prime_92051 : Nat.Prime 92051 := prime_of_valid (c := cert_92051) (by decide)
theorem prime_92107 : Nat.Prime 92107 := prime_of_valid (c := cert_92107) (by decide)
theorem prime_92111 : Nat.Prime 92111 := prime_of_valid (c := cert_92111) (by decide)
theorem prime_92119 : Nat.Prime 92119 := prime_of_valid (c := cert_92119) (by decide)
theorem prime_92143 : Nat.Prime 92143 := prime_of_valid (c := cert_92143) (by decide)
theorem prime_92153 : Nat.Prime 92153 := prime_of_valid (c := cert_92153) (by decide)
theorem prime_92177 : Nat.Prime 92177 := prime_of_valid (c := cert_92177) (by decide)
theorem prime_92179 : Nat.Prime 92179 := prime_of_valid (c := cert_92179) (by decide)
theorem prime_92189 : Nat.Prime 92189 := prime_of_valid (c := cert_92189) (by decide)
theorem prime_92219 : Nat.Prime 92219 := prime_of_valid (c := cert_92219) (by decide)
theorem prime_92221 : Nat.Prime 92221 := prime_of_valid (c := cert_92221) (by decide)
theorem prime_92227 : Nat.Prime 92227 := prime_of_valid (c := cert_92227) (by decide)
theorem prime_92233 : Nat.Prime 92233 := prime_of_valid (c := cert_92233) (by decide)
theorem prime_92237 : Nat.Prime 92237 := prime_of_valid (c := cert_92237) (by decide)
theorem prime_92243 : Nat.Prime 92243 := prime_of_valid (c := cert_92243) (by decide)
theorem prime_92251 : Nat.Prime 92251 := prime_of_valid (c := cert_92251) (by decide)
theorem prime_92269 : Nat.Prime 92269 := prime_of_valid (c := cert_92269) (by decide)
theorem prime_92311 : Nat.Prime 92311 := prime_of_valid (c := cert_92311) (by decide)
theorem prime_92317 : Nat.Prime 92317 := prime_of_valid (c := cert_92317) (by decide)
theorem prime_92333 : Nat.Prime 92333 := prime_of_valid (c := cert_92333) (by decide)
theorem prime_92347 : Nat.Prime 92347 := prime_of_valid (c := cert_92347) (by decide)
theorem prime_92353 : Nat.Prime 92353 := prime_of_valid (c := cert_92353) (by decide)
theorem prime_92357 : Nat.Prime 92357 := prime_of_valid (c := cert_92357) (by decide)
theorem prime_92363 : Nat.Prime 92363 := prime_of_valid (c := cert_92363) (by decide)
theorem prime_92369 : Nat.Prime 92369 := prime_of_valid (c := cert_92369) (by decide)
theorem prime_92383 : Nat.Prime 92383 := prime_of_valid (c := cert_92383) (by decide)
theorem prime_92399 : Nat.Prime 92399 := prime_of_valid (c := cert_92399) (by decide)
theorem prime_92401 : Nat.Prime 92401 := prime_of_valid (c := cert_92401) (by decide)
theorem prime_92413 : Nat.Prime 92413 := prime_of_valid (c := cert_92413) (by decide)
theorem prime_92419 : Nat.Prime 92419 := prime_of_valid (c := cert_92419) (by decide)
theorem prime_92431 : Nat.Prime 92431 := prime_of_valid (c := cert_92431) (by decide)
theorem prime_92459 : Nat.Prime 92459 := prime_of_valid (c := cert_92459) (by decide)
theorem prime_92461 : Nat.Prime 92461 := prime_of_valid (c := cert_92461) (by decide)
theorem prime_92467 : Nat.Prime 92467 := prime_of_valid (c := cert_92467) (by decide)
theorem prime_92479 : Nat.Prime 92479 := prime_of_valid (c := cert_92479) (by decide)
theorem prime_92489 : Nat.Prime 92489 := prime_of_valid (c := cert_92489) (by decide)
theorem prime_92507 : Nat.Prime 92507 := prime_of_valid (c := cert_92507) (by decide)
theorem prime_92551 : Nat.Prime 92551 := prime_of_valid (c := cert_92551) (by decide)
theorem prime_92557 : Nat.Prime 92557 := prime_of_valid (c := cert_92557) (by decide)
theorem prime_92567 : Nat.Prime 92567 := prime_of_valid (c := cert_92567) (by decide)
theorem prime_92569 : Nat.Prime 92569 := prime_of_valid (c := cert_92569) (by decide)
theorem prime_92581 : Nat.Prime 92581 := prime_of_valid (c := cert_92581) (by decide)
theorem prime_92593 : Nat.Prime 92593 := prime_of_valid (c := cert_92593) (by decide)
theorem prime_92623 : Nat.Prime 92623 := prime_of_valid (c := cert_92623) (by decide)
theorem prime_92639 : Nat.Prime 92639 := prime_of_valid (c := cert_92639) (by decide)
theorem prime_92641 : Nat.Prime 92641 := prime_of_valid (c := cert_92641) (by decide)
theorem prime_92669 : Nat.Prime 92669 := prime_of_valid (c := cert_92669) (by decide)
theorem prime_92671 : Nat.Prime 92671 := prime_of_valid (c := cert_92671) (by decide)
theorem prime_92681 : Nat.Prime 92681 := prime_of_valid (c := cert_92681) (by decide)
theorem prime_92683 : Nat.Prime 92683 := prime_of_valid (c := cert_92683) (by decide)
theorem prime_92693 : Nat.Prime 92693 := prime_of_valid (c := cert_92693) (by decide)
theorem prime_92699 : Nat.Prime 92699 := prime_of_valid (c := cert_92699) (by decide)
theorem prime_92707 : Nat.Prime 92707 := prime_of_valid (c := cert_92707) (by decide)
theorem prime_92717 : Nat.Prime 92717 := prime_of_valid (c := cert_92717) (by decide)
theorem prime_92723 : Nat.Prime 92723 := prime_of_valid (c := cert_92723) (by decide)
theorem prime_92737 : Nat.Prime 92737 := prime_of_valid (c := cert_92737) (by decide)
theorem prime_92753 : Nat.Prime 92753 := prime_of_valid (c := cert_92753) (by decide)
theorem prime_92761 : Nat.Prime 92761 := prime_of_valid (c := cert_92761) (by decide)
theorem prime_92767 : Nat.Prime 92767 := prime_of_valid (c := cert_92767) (by decide)
theorem prime_92779 : Nat.Prime 92779 := prime_of_valid (c := cert_92779) (by decide)
theorem prime_92789 : Nat.Prime 92789 := prime_of_valid (c := cert_92789) (by decide)
theorem prime_92801 : Nat.Prime 92801 := prime_of_valid (c := cert_92801) (by decide)
theorem prime_92821 : Nat.Prime 92821 := prime_of_valid (c := cert_92821) (by decide)
theorem prime_92831 : Nat.Prime 92831 := prime_of_valid (c := cert_92831) (by decide)
theorem prime_92849 : Nat.Prime 92849 := prime_of_valid (c := cert_92849) (by decide)
theorem prime_92857 : Nat.Prime 92857 := prime_of_valid (c := cert_92857) (by decide)
theorem prime_92861 : Nat.Prime 92861 := prime_of_valid (c := cert_92861) (by decide)
theorem prime_92863 : Nat.Prime 92863 := prime_of_valid (c := cert_92863) (by decide)
theorem prime_92893 : Nat.Prime 92893 := prime_of_valid (c := cert_92893) (by decide)
theorem prime_92899 : Nat.Prime 92899 := prime_of_valid (c := cert_92899) (by decide)
theorem prime_92927 : Nat.Prime 92927 := prime_of_valid (c := cert_92927) (by decide)
theorem prime_92941 : Nat.Prime 92941 := prime_of_valid (c := cert_92941) (by decide)
theorem prime_92951 : Nat.Prime 92951 := prime_of_valid (c := cert_92951) (by decide)
theorem prime_92957 : Nat.Prime 92957 := prime_of_valid (c := cert_92957) (by decide)
theorem prime_92959 : Nat.Prime 92959 := prime_of_valid (c := cert_92959) (by decide)
theorem prime_92987 : Nat.Prime 92987 := prime_of_valid (c := cert_92987) (by decide)
theorem prime_92993 : Nat.Prime 92993 := prime_of_valid (c := cert_92993) (by decide)
theorem prime_93001 : Nat.Prime 93001 := prime_of_valid (c := cert_93001) (by decide)
theorem prime_93047 : Nat.Prime 93047 := prime_of_valid (c := cert_93047) (by decide)
theorem prime_93053 : Nat.Prime 93053 := prime_of_valid (c := cert_93053) (by decide)
theorem prime_93059 : Nat.Prime 93059 := prime_of_valid (c := cert_93059) (by decide)
theorem prime_93077 : Nat.Prime 93077 := prime_of_valid (c := cert_93077) (by decide)
theorem prime_93083 : Nat.Prime 93083 := prime_of_valid (c := cert_93083) (by decide)
theorem prime_93097 : Nat.Prime 93097 := prime_of_valid (c := cert_93097) (by decide)
theorem prime_93103 : Nat.Prime 93103 := prime_of_valid (c := cert_93103) (by decide)
theorem prime_93131 : Nat.Prime 93131 := prime_of_valid (c := cert_93131) (by decide)
theorem prime_93139 : Nat.Prime 93139 := prime_of_valid (c := cert_93139) (by decide)
theorem prime_93151 : Nat.Prime 93151 := prime_of_valid (c := cert_93151) (by decide)
theorem prime_93169 : Nat.Prime 93169 := prime_of_valid (c := cert_93169) (by decide)
theorem prime_93179 : Nat.Prime 93179 := prime_of_valid (c := cert_93179) (by decide)
theorem prime_93187 : Nat.Prime 93187 := prime_of_valid (c := cert_93187) (by decide)
theorem prime_93199 : Nat.Prime 93199 := prime_of_valid (c := cert_93199) (by decide)
theorem prime_93229 : Nat.Prime 93229 := prime_of_valid (c := cert_93229) (by decide)
theorem prime_93239 : Nat.Prime 93239 := prime_of_valid (c := cert_93239) (by decide)
theorem prime_93241 : Nat.Prime 93241 := prime_of_valid (c := cert_93241) (by decide)
theorem prime_93251 : Nat.Prime 93251 := prime_of_valid (c := cert_93251) (by decide)
theorem prime_93253 : Nat.Prime 93253 := prime_of_valid (c := cert_93253) (by decide)
theorem prime_93257 : Nat.Prime 93257 := prime_of_valid (c := cert_93257) (by decide)
theorem prime_93263 : Nat.Prime 93263 := prime_of_valid (c := cert_93263) (by decide)
theorem prime_93281 : Nat.Prime 93281 := prime_of_valid (c := cert_93281) (by decide)
theorem prime_93283 : Nat.Prime 93283 := prime_of_valid (c := cert_93283) (by decide)
theorem prime_93307 : Nat.Prime 93307 := prime_of_valid (c := cert_93307) (by decide)
theorem prime_93323 : Nat.Prime 93323 := prime_of_valid (c := cert_93323) (by decide)
theorem prime_93329 : Nat.Prime 93329 := prime_of_valid (c := cert_93329) (by decide)
theorem prime_93337 : Nat.Prime 93337 := prime_of_valid (c := cert_93337) (by decide)
theorem prime_93371 : Nat.Prime 93371 := prime_of_valid (c := cert_93371) (by decide)
theorem prime_93377 : Nat.Prime 93377 := prime_of_valid (c := cert_93377) (by decide)
theorem prime_93383 : Nat.Prime 93383 := prime_of_valid (c := cert_93383) (by decide)
theorem prime_93419 : Nat.Prime 93419 := prime_of_valid (c := cert_93419) (by decide)
theorem prime_93427 : Nat.Prime 93427 := prime_of_valid (c := cert_93427) (by decide)
theorem prime_93463 : Nat.Prime 93463 := prime_of_valid (c := cert_93463) (by decide)
theorem prime_93479 : Nat.Prime 93479 := prime_of_valid (c := cert_93479) (by decide)
theorem prime_93481 : Nat.Prime 93481 := prime_of_valid (c := cert_93481) (by decide)
theorem prime_93487 : Nat.Prime 93487 := prime_of_valid (c := cert_93487) (by decide)
theorem prime_93491 : Nat.Prime 93491 := prime_of_valid (c := cert_93491) (by decide)
theorem prime_93493 : Nat.Prime 93493 := prime_of_valid (c := cert_93493) (by decide)
theorem prime_93497 : Nat.Prime 93497 := prime_of_valid (c := cert_93497) (by decide)
theorem prime_93503 : Nat.Prime 93503 := prime_of_valid (c := cert_93503) (by decide)
theorem prime_93523 : Nat.Prime 93523 := prime_of_valid (c := cert_93523) (by decide)
theorem prime_93529 : Nat.Prime 93529 := prime_of_valid (c := cert_93529) (by decide)
theorem prime_93553 : Nat.Prime 93553 := prime_of_valid (c := cert_93553) (by decide)
theorem prime_93557 : Nat.Prime 93557 := prime_of_valid (c := cert_93557) (by decide)
theorem prime_93559 : Nat.Prime 93559 := prime_of_valid (c := cert_93559) (by decide)
theorem prime_93563 : Nat.Prime 93563 := prime_of_valid (c := cert_93563) (by decide)
theorem prime_93581 : Nat.Prime 93581 := prime_of_valid (c := cert_93581) (by decide)
theorem prime_93601 : Nat.Prime 93601 := prime_of_valid (c := cert_93601) (by decide)
theorem prime_93607 : Nat.Prime 93607 := prime_of_valid (c := cert_93607) (by decide)
theorem prime_93629 : Nat.Prime 93629 := prime_of_valid (c := cert_93629) (by decide)
theorem prime_93637 : Nat.Prime 93637 := prime_of_valid (c := cert_93637) (by decide)
theorem prime_93683 : Nat.Prime 93683 := prime_of_valid (c := cert_93683) (by decide)
theorem prime_93701 : Nat.Prime 93701 := prime_of_valid (c := cert_93701) (by decide)
theorem prime_93703 : Nat.Prime 93703 := prime_of_valid (c := cert_93703) (by decide)
theorem prime_93739 : Nat.Prime 93739 := prime_of_valid (c := cert_93739) (by decide)
theorem prime_93763 : Nat.Prime 93763 := prime_of_valid (c := cert_93763) (by decide)
theorem prime_93787 : Nat.Prime 93787 := prime_of_valid (c := cert_93787) (by decide)
theorem prime_93809 : Nat.Prime 93809 := prime_of_valid (c := cert_93809) (by decide)
theorem prime_93811 : Nat.Prime 93811 := prime_of_valid (c := cert_93811) (by decide)
theorem prime_93827 : Nat.Prime 93827 := prime_of_valid (c := cert_93827) (by decide)
theorem prime_93851 : Nat.Prime 93851 := prime_of_valid (c := cert_93851) (by decide)
theorem prime_93871 : Nat.Prime 93871 := prime_of_valid (c := cert_93871) (by decide)
theorem prime_93893 : Nat.Prime 93893 := prime_of_valid (c := cert_93893) (by decide)
theorem prime_93901 : Nat.Prime 93901 := prime_of_valid (c := cert_93901) (by decide)
theorem prime_93911 : Nat.Prime 93911 := prime_of_valid (c := cert_93911) (by decide)
theorem prime_93913 : Nat.Prime 93913 := prime_of_valid (c := cert_93913) (by decide)
theorem prime_93937 : Nat.Prime 93937 := prime_of_valid (c := cert_93937) (by decide)
theorem prime_93941 : Nat.Prime 93941 := prime_of_valid (c := cert_93941) (by decide)
theorem prime_93949 : Nat.Prime 93949 := prime_of_valid (c := cert_93949) (by decide)
theorem prime_93967 : Nat.Prime 93967 := prime_of_valid (c := cert_93967) (by decide)
theorem prime_93971 : Nat.Prime 93971 := prime_of_valid (c := cert_93971) (by decide)
theorem prime_93979 : Nat.Prime 93979 := prime_of_valid (c := cert_93979) (by decide)
theorem prime_93983 : Nat.Prime 93983 := prime_of_valid (c := cert_93983) (by decide)
theorem prime_93997 : Nat.Prime 93997 := prime_of_valid (c := cert_93997) (by decide)
theorem prime_94007 : Nat.Prime 94007 := prime_of_valid (c := cert_94007) (by decide)
theorem prime_94009 : Nat.Prime 94009 := prime_of_valid (c := cert_94009) (by decide)
theorem prime_94033 : Nat.Prime 94033 := prime_of_valid (c := cert_94033) (by decide)
theorem prime_94049 : Nat.Prime 94049 := prime_of_valid (c := cert_94049) (by decide)
theorem prime_94063 : Nat.Prime 94063 := prime_of_valid (c := cert_94063) (by decide)
theorem prime_94079 : Nat.Prime 94079 := prime_of_valid (c := cert_94079) (by decide)
theorem prime_94099 : Nat.Prime 94099 := prime_of_valid (c := cert_94099) (by decide)
theorem prime_94109 : Nat.Prime 94109 := prime_of_valid (c := cert_94109) (by decide)
theorem prime_94111 : Nat.Prime 94111 := prime_of_valid (c := cert_94111) (by decide)
theorem prime_94117 : Nat.Prime 94117 := prime_of_valid (c := cert_94117) (by decide)
theorem prime_94121 : Nat.Prime 94121 := prime_of_valid (c := cert_94121) (by decide)
theorem prime_94151 : Nat.Prime 94151 := prime_of_valid (c := cert_94151) (by decide)
theorem prime_94153 : Nat.Prime 94153 := prime_of_valid (c := cert_94153) (by decide)
theorem prime_94169 : Nat.Prime 94169 := prime_of_valid (c := cert_94169) (by decide)
theorem prime_94201 : Nat.Prime 94201 := prime_of_valid (c := cert_94201) (by decide)
theorem prime_94219 : Nat.Prime 94219 := prime_of_valid (c := cert_94219) (by decide)
theorem prime_94229 : Nat.Prime 94229 := prime_of_valid (c := cert_94229) (by decide)
theorem prime_94253 : Nat.Prime 94253 := prime_of_valid (c := cert_94253) (by decide)
theorem prime_94261 : Nat.Prime 94261 := prime_of_valid (c := cert_94261) (by decide)
theorem prime_94291 : Nat.Prime 94291 := prime_of_valid (c := cert_94291) (by decide)
theorem prime_94307 : Nat.Prime 94307 := prime_of_valid (c := cert_94307) (by decide)
theorem prime_94309 : Nat.Prime 94309 := prime_of_valid (c := cert_94309) (by decide)
theorem prime_94321 : Nat.Prime 94321 := prime_of_valid (c := cert_94321) (by decide)
theorem prime_94331 : Nat.Prime 94331 := prime_of_valid (c := cert_94331) (by decide)
theorem prime_94343 : Nat.Prime 94343 := prime_of_valid (c := cert_94343) (by decide)
theorem prime_94349 : Nat.Prime 94349 := prime_of_valid (c := cert_94349) (by decide)
theorem prime_94351 : Nat.Prime 94351 := prime_of_valid (c := cert_94351) (by decide)
theorem prime_94379 : Nat.Prime 94379 := prime_of_valid (c := cert_94379) (by decide)
theorem prime_94397 : Nat.Prime 94397 := prime_of_valid (c := cert_94397) (by decide)
theorem prime_94421 : Nat.Prime 94421 := prime_of_valid (c := cert_94421) (by decide)
theorem prime_94427 : Nat.Prime 94427 := prime_of_valid (c := cert_94427) (by decide)
theorem prime_94433 : Nat.Prime 94433 := prime_of_valid (c := cert_94433) (by decide)
theorem prime_94439 : Nat.Prime 94439 := prime_of_valid (c := cert_94439) (by decide)
theorem prime_94441 : Nat.Prime 94441 := prime_of_valid (c := cert_94441) (by decide)
theorem prime_94447 : Nat.Prime 94447 := prime_of_valid (c := cert_94447) (by decide)
theorem prime_94463 : Nat.Prime 94463 := prime_of_valid (c := cert_94463) (by decide)
theorem prime_94483 : Nat.Prime 94483 := prime_of_valid (c := cert_94483) (by decide)
theorem prime_94513 : Nat.Prime 94513 := prime_of_valid (c := cert_94513) (by decide)
theorem prime_94529 : Nat.Prime 94529 := prime_of_valid (c := cert_94529) (by decide)
theorem prime_94531 : Nat.Prime 94531 := prime_of_valid (c := cert_94531) (by decide)
theorem prime_94541 : Nat.Prime 94541 := prime_of_valid (c := cert_94541) (by decide)
theorem prime_94543 : Nat.Prime 94543 := prime_of_valid (c := cert_94543) (by decide)
theorem prime_94559 : Nat.Prime 94559 := prime_of_valid (c := cert_94559) (by decide)
theorem prime_94561 : Nat.Prime 94561 := prime_of_valid (c := cert_94561) (by decide)
theorem prime_94573 : Nat.Prime 94573 := prime_of_valid (c := cert_94573) (by decide)
theorem prime_94597 : Nat.Prime 94597 := prime_of_valid (c := cert_94597) (by decide)
theorem prime_94603 : Nat.Prime 94603 := prime_of_valid (c := cert_94603) (by decide)
theorem prime_94613 : Nat.Prime 94613 := prime_of_valid (c := cert_94613) (by decide)
theorem prime_94651 : Nat.Prime 94651 := prime_of_valid (c := cert_94651) (by decide)
theorem prime_94687 : Nat.Prime 94687 := prime_of_valid (c := cert_94687) (by decide)
theorem prime_94723 : Nat.Prime 94723 := prime_of_valid (c := cert_94723) (by decide)
theorem prime_94727 : Nat.Prime 94727 := prime_of_valid (c := cert_94727) (by decide)
theorem prime_94747 : Nat.Prime 94747 := prime_of_valid (c := cert_94747) (by decide)
theorem prime_94771 : Nat.Prime 94771 := prime_of_valid (c := cert_94771) (by decide)
theorem prime_94781 : Nat.Prime 94781 := prime_of_valid (c := cert_94781) (by decide)
theorem prime_94789 : Nat.Prime 94789 := prime_of_valid (c := cert_94789) (by decide)
theorem prime_94793 : Nat.Prime 94793 := prime_of_valid (c := cert_94793) (by decide)
theorem prime_94811 : Nat.Prime 94811 := prime_of_valid (c := cert_94811) (by decide)
theorem prime_94819 : Nat.Prime 94819 := prime_of_valid (c := cert_94819) (by decide)
theorem prime_94823 : Nat.Prime 94823 := prime_of_valid (c := cert_94823) (by decide)
theorem prime_94837 : Nat.Prime 94837 := prime_of_valid (c := cert_94837) (by decide)
theorem prime_94841 : Nat.Prime 94841 := prime_of_valid (c := cert_94841) (by decide)
theorem prime_94847 : Nat.Prime 94847 := prime_of_valid (c := cert_94847) (by decide)
theorem prime_94849 : Nat.Prime 94849 := prime_of_valid (c := cert_94849) (by decide)
theorem prime_94903 : Nat.Prime 94903 := prime_of_valid (c := cert_94903) (by decide)
theorem prime_94907 : Nat.Prime 94907 := prime_of_valid (c := cert_94907) (by decide)
theorem prime_94933 : Nat.Prime 94933 := prime_of_valid (c := cert_94933) (by decide)
theorem prime_94949 : Nat.Prime 94949 := prime_of_valid (c := cert_94949) (by decide)
theorem prime_94993 : Nat.Prime 94993 := prime_of_valid (c := cert_94993) (by decide)
theorem prime_94999 : Nat.Prime 94999 := prime_of_valid (c := cert_94999) (by decide)
theorem prime_95003 : Nat.Prime 95003 := prime_of_valid (c := cert_95003) (by decide)
theorem prime_95009 : Nat.Prime 95009 := prime_of_valid (c := cert_95009) (by decide)
theorem prime_95021 : Nat.Prime 95021 := prime_of_valid (c := cert_95021) (by decide)
theorem prime_95027 : Nat.Prime 95027 := prime_of_valid (c := cert_95027) (by decide)
theorem prime_95063 : Nat.Prime 95063 := prime_of_valid (c := cert_95063) (by decide)
theorem prime_95083 : Nat.Prime 95083 := prime_of_valid (c := cert_95083) (by decide)
theorem prime_95087 : Nat.Prime 95087 := prime_of_valid (c := cert_95087) (by decide)
theorem prime_95107 : Nat.Prime 95107 := prime_of_valid (c := cert_95107) (by decide)
theorem prime_95131 : Nat.Prime 95131 := prime_of_valid (c := cert_95131) (by decide)
theorem prime_95143 : Nat.Prime 95143 := prime_of_valid (c := cert_95143) (by decide)
theorem prime_95153 : Nat.Prime 95153 := prime_of_valid (c := cert_95153) (by decide)
theorem prime_95177 : Nat.Prime 95177 := prime_of_valid (c := cert_95177) (by decide)
theorem prime_95189 : Nat.Prime 95189 := prime_of_valid (c := cert_95189) (by decide)
theorem prime_95191 : Nat.Prime 95191 := prime_of_valid (c := cert_95191) (by decide)
theorem prime_95213 : Nat.Prime 95213 := prime_of_valid (c := cert_95213) (by decide)
theorem prime_95233 : Nat.Prime 95233 := prime_of_valid (c := cert_95233) (by decide)
theorem prime_95239 : Nat.Prime 95239 := prime_of_valid (c := cert_95239) (by decide)
theorem prime_95257 : Nat.Prime 95257 := prime_of_valid (c := cert_95257) (by decide)
theorem prime_95261 : Nat.Prime 95261 := prime_of_valid (c := cert_95261) (by decide)
theorem prime_95273 : Nat.Prime 95273 := prime_of_valid (c := cert_95273) (by decide)
theorem prime_95279 : Nat.Prime 95279 := prime_of_valid (c := cert_95279) (by decide)
theorem prime_95287 : Nat.Prime 95287 := prime_of_valid (c := cert_95287) (by decide)
theorem prime_95311 : Nat.Prime 95311 := prime_of_valid (c := cert_95311) (by decide)
theorem prime_95317 : Nat.Prime 95317 := prime_of_valid (c := cert_95317) (by decide)
theorem prime_95339 : Nat.Prime 95339 := prime_of_valid (c := cert_95339) (by decide)
theorem prime_95369 : Nat.Prime 95369 := prime_of_valid (c := cert_95369) (by decide)
theorem prime_95383 : Nat.Prime 95383 := prime_of_valid (c := cert_95383) (by decide)
theorem prime_95401 : Nat.Prime 95401 := prime_of_valid (c := cert_95401) (by decide)
theorem prime_95413 : Nat.Prime 95413 := prime_of_valid (c := cert_95413) (by decide)
theorem prime_95419 : Nat.Prime 95419 := prime_of_valid (c := cert_95419) (by decide)
theorem prime_95429 : Nat.Prime 95429 := prime_of_valid (c := cert_95429) (by decide)
theorem prime_95441 : Nat.Prime 95441 := prime_of_valid (c := cert_95441) (by decide)
theorem prime_95443 : Nat.Prime 95443 := prime_of_valid (c := cert_95443) (by decide)
theorem prime_95461 : Nat.Prime 95461 := prime_of_valid (c := cert_95461) (by decide)
theorem prime_95467 : Nat.Prime 95467 := prime_of_valid (c := cert_95467) (by decide)
theorem prime_95471 : Nat.Prime 95471 := prime_of_valid (c := cert_95471) (by decide)
theorem prime_95479 : Nat.Prime 95479 := prime_of_valid (c := cert_95479) (by decide)
theorem prime_95483 : Nat.Prime 95483 := prime_of_valid (c := cert_95483) (by decide)
theorem prime_95507 : Nat.Prime 95507 := prime_of_valid (c := cert_95507) (by decide)
theorem prime_95527 : Nat.Prime 95527 := prime_of_valid (c := cert_95527) (by decide)
theorem prime_95531 : Nat.Prime 95531 := prime_of_valid (c := cert_95531) (by decide)
theorem prime_95539 : Nat.Prime 95539 := prime_of_valid (c := cert_95539) (by decide)
theorem prime_95549 : Nat.Prime 95549 := prime_of_valid (c := cert_95549) (by decide)
theorem prime_95561 : Nat.Prime 95561 := prime_of_valid (c := cert_95561) (by decide)
theorem prime_95569 : Nat.Prime 95569 := prime_of_valid (c := cert_95569) (by decide)
theorem prime_95597 : Nat.Prime 95597 := prime_of_valid (c := cert_95597) (by decide)
theorem prime_95603 : Nat.Prime 95603 := prime_of_valid (c := cert_95603) (by decide)
theorem prime_95617 : Nat.Prime 95617 := prime_of_valid (c := cert_95617) (by decide)
theorem prime_95621 : Nat.Prime 95621 := prime_of_valid (c := cert_95621) (by decide)
theorem prime_95629 : Nat.Prime 95629 := prime_of_valid (c := cert_95629) (by decide)
theorem prime_95633 : Nat.Prime 95633 := prime_of_valid (c := cert_95633) (by decide)
theorem prime_95651 : Nat.Prime 95651 := prime_of_valid (c := cert_95651) (by decide)
theorem prime_95701 : Nat.Prime 95701 := prime_of_valid (c := cert_95701) (by decide)
theorem prime_95707 : Nat.Prime 95707 := prime_of_valid (c := cert_95707) (by decide)
theorem prime_95713 : Nat.Prime 95713 := prime_of_valid (c := cert_95713) (by decide)
theorem prime_95723 : Nat.Prime 95723 := prime_of_valid (c := cert_95723) (by decide)
theorem prime_95731 : Nat.Prime 95731 := prime_of_valid (c := cert_95731) (by decide)
theorem prime_95737 : Nat.Prime 95737 := prime_of_valid (c := cert_95737) (by decide)
theorem prime_95747 : Nat.Prime 95747 := prime_of_valid (c := cert_95747) (by decide)
theorem prime_95773 : Nat.Prime 95773 := prime_of_valid (c := cert_95773) (by decide)
theorem prime_95783 : Nat.Prime 95783 := prime_of_valid (c := cert_95783) (by decide)
theorem prime_95789 : Nat.Prime 95789 := prime_of_valid (c := cert_95789) (by decide)
theorem prime_95791 : Nat.Prime 95791 := prime_of_valid (c := cert_95791) (by decide)
theorem prime_95801 : Nat.Prime 95801 := prime_of_valid (c := cert_95801) (by decide)
theorem prime_95803 : Nat.Prime 95803 := prime_of_valid (c := cert_95803) (by decide)
theorem prime_95813 : Nat.Prime 95813 := prime_of_valid (c := cert_95813) (by decide)
theorem prime_95819 : Nat.Prime 95819 := prime_of_valid (c := cert_95819) (by decide)
theorem prime_95857 : Nat.Prime 95857 := prime_of_valid (c := cert_95857) (by decide)
theorem prime_95873 : Nat.Prime 95873 := prime_of_valid (c := cert_95873) (by decide)
theorem prime_95881 : Nat.Prime 95881 := prime_of_valid (c := cert_95881) (by decide)
theorem prime_95891 : Nat.Prime 95891 := prime_of_valid (c := cert_95891) (by decide)
theorem prime_95911 : Nat.Prime 95911 := prime_of_valid (c := cert_95911) (by decide)
theorem prime_95923 : Nat.Prime 95923 := prime_of_valid (c := cert_95923) (by decide)
theorem prime_95929 : Nat.Prime 95929 := prime_of_valid (c := cert_95929) (by decide)
theorem prime_95947 : Nat.Prime 95947 := prime_of_valid (c := cert_95947) (by decide)
theorem prime_95957 : Nat.Prime 95957 := prime_of_valid (c := cert_95957) (by decide)
theorem prime_95959 : Nat.Prime 95959 := prime_of_valid (c := cert_95959) (by decide)
theorem prime_95971 : Nat.Prime 95971 := prime_of_valid (c := cert_95971) (by decide)
theorem prime_95987 : Nat.Prime 95987 := prime_of_valid (c := cert_95987) (by decide)
theorem prime_95989 : Nat.Prime 95989 := prime_of_valid (c := cert_95989) (by decide)
theorem prime_96001 : Nat.Prime 96001 := prime_of_valid (c := cert_96001) (by decide)
theorem prime_96013 : Nat.Prime 96013 := prime_of_valid (c := cert_96013) (by decide)
theorem prime_96017 : Nat.Prime 96017 := prime_of_valid (c := cert_96017) (by decide)
theorem prime_96043 : Nat.Prime 96043 := prime_of_valid (c := cert_96043) (by decide)
theorem prime_96053 : Nat.Prime 96053 := prime_of_valid (c := cert_96053) (by decide)
theorem prime_96059 : Nat.Prime 96059 := prime_of_valid (c := cert_96059) (by decide)
theorem prime_96079 : Nat.Prime 96079 := prime_of_valid (c := cert_96079) (by decide)
theorem prime_96097 : Nat.Prime 96097 := prime_of_valid (c := cert_96097) (by decide)
theorem prime_96137 : Nat.Prime 96137 := prime_of_valid (c := cert_96137) (by decide)
theorem prime_96157 : Nat.Prime 96157 := prime_of_valid (c := cert_96157) (by decide)
theorem prime_96167 : Nat.Prime 96167 := prime_of_valid (c := cert_96167) (by decide)
theorem prime_96181 : Nat.Prime 96181 := prime_of_valid (c := cert_96181) (by decide)
theorem prime_96221 : Nat.Prime 96221 := prime_of_valid (c := cert_96221) (by decide)
theorem prime_96223 : Nat.Prime 96223 := prime_of_valid (c := cert_96223) (by decide)
theorem prime_96233 : Nat.Prime 96233 := prime_of_valid (c := cert_96233) (by decide)
theorem prime_96269 : Nat.Prime 96269 := prime_of_valid (c := cert_96269) (by decide)
theorem prime_96281 : Nat.Prime 96281 := prime_of_valid (c := cert_96281) (by decide)
theorem prime_96293 : Nat.Prime 96293 := prime_of_valid (c := cert_96293) (by decide)
theorem prime_96323 : Nat.Prime 96323 := prime_of_valid (c := cert_96323) (by decide)
theorem prime_96329 : Nat.Prime 96329 := prime_of_valid (c := cert_96329) (by decide)
theorem prime_96337 : Nat.Prime 96337 := prime_of_valid (c := cert_96337) (by decide)
theorem prime_96401 : Nat.Prime 96401 := prime_of_valid (c := cert_96401) (by decide)
theorem prime_96443 : Nat.Prime 96443 := prime_of_valid (c := cert_96443) (by decide)
theorem prime_96451 : Nat.Prime 96451 := prime_of_valid (c := cert_96451) (by decide)
theorem prime_96457 : Nat.Prime 96457 := prime_of_valid (c := cert_96457) (by decide)
theorem prime_96461 : Nat.Prime 96461 := prime_of_valid (c := cert_96461) (by decide)
theorem prime_96469 : Nat.Prime 96469 := prime_of_valid (c := cert_96469) (by decide)
theorem prime_96479 : Nat.Prime 96479 := prime_of_valid (c := cert_96479) (by decide)
theorem prime_96493 : Nat.Prime 96493 := prime_of_valid (c := cert_96493) (by decide)
theorem prime_96497 : Nat.Prime 96497 := prime_of_valid (c := cert_96497) (by decide)
theorem prime_96517 : Nat.Prime 96517 := prime_of_valid (c := cert_96517) (by decide)
theorem prime_96527 : Nat.Prime 96527 := prime_of_valid (c := cert_96527) (by decide)
theorem prime_96553 : Nat.Prime 96553 := prime_of_valid (c := cert_96553) (by decide)
theorem prime_96557 : Nat.Prime 96557 := prime_of_valid (c := cert_96557) (by decide)
theorem prime_96581 : Nat.Prime 96581 := prime_of_valid (c := cert_96581) (by decide)
theorem prime_96587 : Nat.Prime 96587 := prime_of_valid (c := cert_96587) (by decide)
theorem prime_96643 : Nat.Prime 96643 := prime_of_valid (c := cert_96643) (by decide)
theorem prime_96661 : Nat.Prime 96661 := prime_of_valid (c := cert_96661) (by decide)
theorem prime_96667 : Nat.Prime 96667 := prime_of_valid (c := cert_96667) (by decide)
theorem prime_96671 : Nat.Prime 96671 := prime_of_valid (c := cert_96671) (by decide)
theorem prime_96697 : Nat.Prime 96697 := prime_of_valid (c := cert_96697) (by decide)
theorem prime_96703 : Nat.Prime 96703 := prime_of_valid (c := cert_96703) (by decide)
theorem prime_96731 : Nat.Prime 96731 := prime_of_valid (c := cert_96731) (by decide)
theorem prime_96737 : Nat.Prime 96737 := prime_of_valid (c := cert_96737) (by decide)
theorem prime_96739 : Nat.Prime 96739 := prime_of_valid (c := cert_96739) (by decide)
theorem prime_96749 : Nat.Prime 96749 := prime_of_valid (c := cert_96749) (by decide)
theorem prime_96763 : Nat.Prime 96763 := prime_of_valid (c := cert_96763) (by decide)
theorem prime_96769 : Nat.Prime 96769 := prime_of_valid (c := cert_96769) (by decide)
theorem prime_96779 : Nat.Prime 96779 := prime_of_valid (c := cert_96779) (by decide)
theorem prime_96787 : Nat.Prime 96787 := prime_of_valid (c := cert_96787) (by decide)
theorem prime_96797 : Nat.Prime 96797 := prime_of_valid (c := cert_96797) (by decide)
theorem prime_96799 : Nat.Prime 96799 := prime_of_valid (c := cert_96799) (by decide)
theorem prime_96821 : Nat.Prime 96821 := prime_of_valid (c := cert_96821) (by decide)
theorem prime_96823 : Nat.Prime 96823 := prime_of_valid (c := cert_96823) (by decide)
theorem prime_96827 : Nat.Prime 96827 := prime_of_valid (c := cert_96827) (by decide)
theorem prime_96851 : Nat.Prime 96851 := prime_of_valid (c := cert_96851) (by decide)
theorem prime_96857 : Nat.Prime 96857 := prime_of_valid (c := cert_96857) (by decide)
theorem prime_96907 : Nat.Prime 96907 := prime_of_valid (c := cert_96907) (by decide)
theorem prime_96911 : Nat.Prime 96911 := prime_of_valid (c := cert_96911) (by decide)
theorem prime_96973 : Nat.Prime 96973 := prime_of_valid (c := cert_96973) (by decide)
theorem prime_96979 : Nat.Prime 96979 := prime_of_valid (c := cert_96979) (by decide)
theorem prime_96989 : Nat.Prime 96989 := prime_of_valid (c := cert_96989) (by decide)
theorem prime_96997 : Nat.Prime 96997 := prime_of_valid (c := cert_96997) (by decide)
theorem prime_97001 : Nat.Prime 97001 := prime_of_valid (c := cert_97001) (by decide)
theorem prime_97003 : Nat.Prime 97003 := prime_of_valid (c := cert_97003) (by decide)
theorem prime_97007 : Nat.Prime 97007 := prime_of_valid (c := cert_97007) (by decide)
theorem prime_97021 : Nat.Prime 97021 := prime_of_valid (c := cert_97021) (by decide)
theorem prime_97039 : Nat.Prime 97039 := prime_of_valid (c := cert_97039) (by decide)
theorem prime_97073 : Nat.Prime 97073 := prime_of_valid (c := cert_97073) (by decide)
theorem prime_97103 : Nat.Prime 97103 := prime_of_valid (c := cert_97103) (by decide)
theorem prime_97117 : Nat.Prime 97117 := prime_of_valid (c := cert_97117) (by decide)
theorem prime_97127 : Nat.Prime 97127 := prime_of_valid (c := cert_97127) (by decide)
theorem prime_97169 : Nat.Prime 97169 := prime_of_valid (c := cert_97169) (by decide)
theorem prime_97171 : Nat.Prime 97171 := prime_of_valid (c := cert_97171) (by decide)
theorem prime_97177 : Nat.Prime 97177 := prime_of_valid (c := cert_97177) (by decide)
theorem prime_97187 : Nat.Prime 97187 := prime_of_valid (c := cert_97187) (by decide)
theorem prime_97213 : Nat.Prime 97213 := prime_of_valid (c := cert_97213) (by decide)
theorem prime_97231 : Nat.Prime 97231 := prime_of_valid (c := cert_97231) (by decide)
theorem prime_97259 : Nat.Prime 97259 := prime_of_valid (c := cert_97259) (by decide)
theorem prime_97283 : Nat.Prime 97283 := prime_of_valid (c := cert_97283) (by decide)
theorem prime_97301 : Nat.Prime 97301 := prime_of_valid (c := cert_97301) (by decide)
theorem prime_97303 : Nat.Prime 97303 := prime_of_valid (c := cert_97303) (by decide)
theorem prime_97327 : Nat.Prime 97327 := prime_of_valid (c := cert_97327) (by decide)
theorem prime_97367 : Nat.Prime 97367 := prime_of_valid (c := cert_97367) (by decide)
theorem prime_97379 : Nat.Prime 97379 := prime_of_valid (c := cert_97379) (by decide)
theorem prime_97429 : Nat.Prime 97429 := prime_of_valid (c := cert_97429) (by decide)
theorem prime_97441 : Nat.Prime 97441 := prime_of_valid (c := cert_97441) (by decide)
theorem prime_97453 : Nat.Prime 97453 := prime_of_valid (c := cert_97453) (by decide)
theorem prime_97463 : Nat.Prime 97463 := prime_of_valid (c := cert_97463) (by decide)
theorem prime_97499 : Nat.Prime 97499 := prime_of_valid (c := cert_97499) (by decide)
theorem prime_97501 : Nat.Prime 97501 := prime_of_valid (c := cert_97501) (by decide)
theorem prime_97511 : Nat.Prime 97511 := prime_of_valid (c := cert_97511) (by decide)
theorem prime_97523 : Nat.Prime 97523 := prime_of_valid (c := cert_97523) (by decide)
theorem prime_97547 : Nat.Prime 97547 := prime_of_valid (c := cert_97547) (by decide)
theorem prime_97571 : Nat.Prime 97571 := prime_of_valid (c := cert_97571) (by decide)
theorem prime_97577 : Nat.Prime 97577 := prime_of_valid (c := cert_97577) (by decide)
theorem prime_97579 : Nat.Prime 97579 := prime_of_valid (c := cert_97579) (by decide)
theorem prime_97583 : Nat.Prime 97583 := prime_of_valid (c := cert_97583) (by decide)
theorem prime_97607 : Nat.Prime 97607 := prime_of_valid (c := cert_97607) (by decide)
theorem prime_97609 : Nat.Prime 97609 := prime_of_valid (c := cert_97609) (by decide)
theorem prime_97613 : Nat.Prime 97613 := prime_of_valid (c := cert_97613) (by decide)
theorem prime_97649 : Nat.Prime 97649 := prime_of_valid (c := cert_97649) (by decide)
theorem prime_97651 : Nat.Prime 97651 := prime_of_valid (c := cert_97651) (by decide)
theorem prime_97687 : Nat.Prime 97687 := prime_of_valid (c := cert_97687) (by decide)
theorem prime_97711 : Nat.Prime 97711 := prime_of_valid (c := cert_97711) (by decide)
theorem prime_97729 : Nat.Prime 97729 := prime_of_valid (c := cert_97729) (by decide)
theorem prime_97771 : Nat.Prime 97771 := prime_of_valid (c := cert_97771) (by decide)
theorem prime_97777 : Nat.Prime 97777 := prime_of_valid (c := cert_97777) (by decide)
theorem prime_97787 : Nat.Prime 97787 := prime_of_valid (c := cert_97787) (by decide)
theorem prime_97789 : Nat.Prime 97789 := prime_of_valid (c := cert_97789) (by decide)
theorem prime_97813 : Nat.Prime 97813 := prime_of_valid (c := cert_97813) (by decide)
theorem prime_97829 : Nat.Prime 97829 := prime_of_valid (c := cert_97829) (by decide)
theorem prime_97841 : Nat.Prime 97841 := prime_of_valid (c := cert_97841) (by decide)
theorem prime_97843 : Nat.Prime 97843 := prime_of_valid (c := cert_97843) (by decide)
theorem prime_97847 : Nat.Prime 97847 := prime_of_valid (c := cert_97847) (by decide)
theorem prime_97849 : Nat.Prime 97849 := prime_of_valid (c := cert_97849) (by decide)
theorem prime_97861 : Nat.Prime 97861 := prime_of_valid (c := cert_97861) (by decide)
theorem prime_97871 : Nat.Prime 97871 := prime_of_valid (c := cert_97871) (by decide)
theorem prime_97879 : Nat.Prime 97879 := prime_of_valid (c := cert_97879) (by decide)
theorem prime_97883 : Nat.Prime 97883 := prime_of_valid (c := cert_97883) (by decide)
theorem prime_97919 : Nat.Prime 97919 := prime_of_valid (c := cert_97919) (by decide)
theorem prime_97927 : Nat.Prime 97927 := prime_of_valid (c := cert_97927) (by decide)
theorem prime_97931 : Nat.Prime 97931 := prime_of_valid (c := cert_97931) (by decide)
theorem prime_97943 : Nat.Prime 97943 := prime_of_valid (c := cert_97943) (by decide)
theorem prime_97961 : Nat.Prime 97961 := prime_of_valid (c := cert_97961) (by decide)
theorem prime_97967 : Nat.Prime 97967 := prime_of_valid (c := cert_97967) (by decide)
theorem prime_97973 : Nat.Prime 97973 := prime_of_valid (c := cert_97973) (by decide)
theorem prime_98009 : Nat.Prime 98009 := prime_of_valid (c := cert_98009) (by decide)
theorem prime_98017 : Nat.Prime 98017 := prime_of_valid (c := cert_98017) (by decide)
theorem prime_98041 : Nat.Prime 98041 := prime_of_valid (c := cert_98041) (by decide)
theorem prime_98047 : Nat.Prime 98047 := prime_of_valid (c := cert_98047) (by decide)
theorem prime_98057 : Nat.Prime 98057 := prime_of_valid (c := cert_98057) (by decide)
theorem prime_98081 : Nat.Prime 98081 := prime_of_valid (c := cert_98081) (by decide)
theorem prime_98101 : Nat.Prime 98101 := prime_of_valid (c := cert_98101) (by decide)
theorem prime_98123 : Nat.Prime 98123 := prime_of_valid (c := cert_98123) (by decide)
theorem prime_98129 : Nat.Prime 98129 := prime_of_valid (c := cert_98129) (by decide)
theorem prime_98143 : Nat.Prime 98143 := prime_of_valid (c := cert_98143) (by decide)
theorem prime_98207 : Nat.Prime 98207 := prime_of_valid (c := cert_98207) (by decide)
theorem prime_98221 : Nat.Prime 98221 := prime_of_valid (c := cert_98221) (by decide)
theorem prime_98227 : Nat.Prime 98227 := prime_of_valid (c := cert_98227) (by decide)
theorem prime_98251 : Nat.Prime 98251 := prime_of_valid (c := cert_98251) (by decide)
theorem prime_98257 : Nat.Prime 98257 := prime_of_valid (c := cert_98257) (by decide)
theorem prime_98269 : Nat.Prime 98269 := prime_of_valid (c := cert_98269) (by decide)
theorem prime_98297 : Nat.Prime 98297 := prime_of_valid (c := cert_98297) (by decide)
theorem prime_98299 : Nat.Prime 98299 := prime_of_valid (c := cert_98299) (by decide)
theorem prime_98317 : Nat.Prime 98317 := prime_of_valid (c := cert_98317) (by decide)
theorem prime_98321 : Nat.Prime 98321 := prime_of_valid (c := cert_98321) (by decide)
theorem prime_98323 : Nat.Prime 98323 := prime_of_valid (c := cert_98323) (by decide)
theorem prime_98347 : Nat.Prime 98347 := prime_of_valid (c := cert_98347) (by decide)
theorem prime_98369 : Nat.Prime 98369 := prime_of_valid (c := cert_98369) (by decide)
theorem prime_98377 : Nat.Prime 98377 := prime_of_valid (c := cert_98377) (by decide)
theorem prime_98387 : Nat.Prime 98387 := prime_of_valid (c := cert_98387) (by decide)
theorem prime_98389 : Nat.Prime 98389 := prime_of_valid (c := cert_98389) (by decide)
theorem prime_98407 : Nat.Prime 98407 := prime_of_valid (c := cert_98407) (by decide)
theorem prime_98411 : Nat.Prime 98411 := prime_of_valid (c := cert_98411) (by decide)
theorem prime_98429 : Nat.Prime 98429 := prime_of_valid (c := cert_98429) (by decide)
theorem prime_98443 : Nat.Prime 98443 := prime_of_valid (c := cert_98443) (by decide)
theorem prime_98453 : Nat.Prime 98453 := prime_of_valid (c := cert_98453) (by decide)
theorem prime_98459 : Nat.Prime 98459 := prime_of_valid (c := cert_98459) (by decide)
theorem prime_98467 : Nat.Prime 98467 := prime_of_valid (c := cert_98467) (by decide)
theorem prime_98473 : Nat.Prime 98473 := prime_of_valid (c := cert_98473) (by decide)
theorem prime_98479 : Nat.Prime 98479 := prime_of_valid (c := cert_98479) (by decide)
theorem prime_98491 : Nat.Prime 98491 := prime_of_valid (c := cert_98491) (by decide)
theorem prime_98533 : Nat.Prime 98533 := prime_of_valid (c := cert_98533) (by decide)
theorem prime_98543 : Nat.Prime 98543 := prime_of_valid (c := cert_98543) (by decide)
theorem prime_98561 : Nat.Prime 98561 := prime_of_valid (c := cert_98561) (by decide)
theorem prime_98563 : Nat.Prime 98563 := prime_of_valid (c := cert_98563) (by decide)
theorem prime_98573 : Nat.Prime 98573 := prime_of_valid (c := cert_98573) (by decide)
theorem prime_98597 : Nat.Prime 98597 := prime_of_valid (c := cert_98597) (by decide)
theorem prime_98621 : Nat.Prime 98621 := prime_of_valid (c := cert_98621) (by decide)
theorem prime_98627 : Nat.Prime 98627 := prime_of_valid (c := cert_98627) (by decide)
theorem prime_98639 : Nat.Prime 98639 := prime_of_valid (c := cert_98639) (by decide)
theorem prime_98641 : Nat.Prime 98641 := prime_of_valid (c := cert_98641) (by decide)
theorem prime_98663 : Nat.Prime 98663 := prime_of_valid (c := cert_98663) (by decide)
theorem prime_98669 : Nat.Prime 98669 := prime_of_valid (c := cert_98669) (by decide)
theorem prime_98689 : Nat.Prime 98689 := prime_of_valid (c := cert_98689) (by decide)
theorem prime_98711 : Nat.Prime 98711 := prime_of_valid (c := cert_98711) (by decide)
theorem prime_98717 : Nat.Prime 98717 := prime_of_valid (c := cert_98717) (by decide)
theorem prime_98729 : Nat.Prime 98729 := prime_of_valid (c := cert_98729) (by decide)
theorem prime_98731 : Nat.Prime 98731 := prime_of_valid (c := cert_98731) (by decide)
theorem prime_98737 : Nat.Prime 98737 := prime_of_valid (c := cert_98737) (by decide)
theorem prime_98779 : Nat.Prime 98779 := prime_of_valid (c := cert_98779) (by decide)
theorem prime_98801 : Nat.Prime 98801 := prime_of_valid (c := cert_98801) (by decide)
theorem prime_98807 : Nat.Prime 98807 := prime_of_valid (c := cert_98807) (by decide)
theorem prime_98837 : Nat.Prime 98837 := prime_of_valid (c := cert_98837) (by decide)
theorem prime_98849 : Nat.Prime 98849 := prime_of_valid (c := cert_98849) (by decide)
theorem prime_98867 : Nat.Prime 98867 := prime_of_valid (c := cert_98867) (by decide)
theorem prime_98869 : Nat.Prime 98869 := prime_of_valid (c := cert_98869) (by decide)
theorem prime_98887 : Nat.Prime 98887 := prime_of_valid (c := cert_98887) (by decide)
theorem prime_98893 : Nat.Prime 98893 := prime_of_valid (c := cert_98893) (by decide)
theorem prime_98899 : Nat.Prime 98899 := prime_of_valid (c := cert_98899) (by decide)
theorem prime_98909 : Nat.Prime 98909 := prime_of_valid (c := cert_98909) (by decide)
theorem prime_98911 : Nat.Prime 98911 := prime_of_valid (c := cert_98911) (by decide)
theorem prime_98929 : Nat.Prime 98929 := prime_of_valid (c := cert_98929) (by decide)
theorem prime_98939 : Nat.Prime 98939 := prime_of_valid (c := cert_98939) (by decide)
theorem prime_98947 : Nat.Prime 98947 := prime_of_valid (c := cert_98947) (by decide)
theorem prime_98953 : Nat.Prime 98953 := prime_of_valid (c := cert_98953) (by decide)
theorem prime_98963 : Nat.Prime 98963 := prime_of_valid (c := cert_98963) (by decide)
theorem prime_98981 : Nat.Prime 98981 := prime_of_valid (c := cert_98981) (by decide)
theorem prime_98993 : Nat.Prime 98993 := prime_of_valid (c := cert_98993) (by decide)
theorem prime_98999 : Nat.Prime 98999 := prime_of_valid (c := cert_98999) (by decide)
theorem prime_99017 : Nat.Prime 99017 := prime_of_valid (c := cert_99017) (by decide)
theorem prime_99023 : Nat.Prime 99023 := prime_of_valid (c := cert_99023) (by decide)
theorem prime_99041 : Nat.Prime 99041 := prime_of_valid (c := cert_99041) (by decide)
theorem prime_99053 : Nat.Prime 99053 := prime_of_valid (c := cert_99053) (by decide)
theorem prime_99079 : Nat.Prime 99079 := prime_of_valid (c := cert_99079) (by decide)
theorem prime_99083 : Nat.Prime 99083 := prime_of_valid (c := cert_99083) (by decide)
theorem prime_99089 : Nat.Prime 99089 := prime_of_valid (c := cert_99089) (by decide)
theorem prime_99103 : Nat.Prime 99103 := prime_of_valid (c := cert_99103) (by decide)
theorem prime_99109 : Nat.Prime 99109 := prime_of_valid (c := cert_99109) (by decide)
theorem prime_99119 : Nat.Prime 99119 := prime_of_valid (c := cert_99119) (by decide)
theorem prime_99133 : Nat.Prime 99133 := prime_of_valid (c := cert_99133) (by decide)
theorem prime_99173 : Nat.Prime 99173 := prime_of_valid (c := cert_99173) (by decide)
theorem prime_99181 : Nat.Prime 99181 := prime_of_valid (c := cert_99181) (by decide)
theorem prime_99191 : Nat.Prime 99191 := prime_of_valid (c := cert_99191) (by decide)
theorem prime_99223 : Nat.Prime 99223 := prime_of_valid (c := cert_99223) (by decide)
theorem prime_99251 : Nat.Prime 99251 := prime_of_valid (c := cert_99251) (by decide)
theorem prime_99257 : Nat.Prime 99257 := prime_of_valid (c := cert_99257) (by decide)
theorem prime_99259 : Nat.Prime 99259 := prime_of_valid (c := cert_99259) (by decide)
theorem prime_99289 : Nat.Prime 99289 := prime_of_valid (c := cert_99289) (by decide)
theorem prime_99317 : Nat.Prime 99317 := prime_of_valid (c := cert_99317) (by decide)
theorem prime_99367 : Nat.Prime 99367 := prime_of_valid (c := cert_99367) (by decide)
theorem prime_99371 : Nat.Prime 99371 := prime_of_valid (c := cert_99371) (by decide)
theorem prime_99377 : Nat.Prime 99377 := prime_of_valid (c := cert_99377) (by decide)
theorem prime_99391 : Nat.Prime 99391 := prime_of_valid (c := cert_99391) (by decide)
theorem prime_99397 : Nat.Prime 99397 := prime_of_valid (c := cert_99397) (by decide)
theorem prime_99401 : Nat.Prime 99401 := prime_of_valid (c := cert_99401) (by decide)
theorem prime_99409 : Nat.Prime 99409 := prime_of_valid (c := cert_99409) (by decide)
theorem prime_99431 : Nat.Prime 99431 := prime_of_valid (c := cert_99431) (by decide)
theorem prime_99439 : Nat.Prime 99439 := prime_of_valid (c := cert_99439) (by decide)
theorem prime_99469 : Nat.Prime 99469 := prime_of_valid (c := cert_99469) (by decide)
theorem prime_99487 : Nat.Prime 99487 := prime_of_valid (c := cert_99487) (by decide)
theorem prime_99497 : Nat.Prime 99497 := prime_of_valid (c := cert_99497) (by decide)
theorem prime_99523 : Nat.Prime 99523 := prime_of_valid (c := cert_99523) (by decide)
theorem prime_99527 : Nat.Prime 99527 := prime_of_valid (c := cert_99527) (by decide)
theorem prime_99529 : Nat.Prime 99529 := prime_of_valid (c := cert_99529) (by decide)
theorem prime_99551 : Nat.Prime 99551 := prime_of_valid (c := cert_99551) (by decide)
theorem prime_99559 : Nat.Prime 99559 := prime_of_valid (c := cert_99559) (by decide)
theorem prime_99563 : Nat.Prime 99563 := prime_of_valid (c := cert_99563) (by decide)
theorem prime_99571 : Nat.Prime 99571 := prime_of_valid (c := cert_99571) (by decide)
theorem prime_99581 : Nat.Prime 99581 := prime_of_valid (c := cert_99581) (by decide)
theorem prime_99607 : Nat.Prime 99607 := prime_of_valid (c := cert_99607) (by decide)
theorem prime_99611 : Nat.Prime 99611 := prime_of_valid (c := cert_99611) (by decide)
theorem prime_99623 : Nat.Prime 99623 := prime_of_valid (c := cert_99623) (by decide)
theorem prime_99643 : Nat.Prime 99643 := prime_of_valid (c := cert_99643) (by decide)
theorem prime_99661 : Nat.Prime 99661 := prime_of_valid (c := cert_99661) (by decide)
theorem prime_99667 : Nat.Prime 99667 := prime_of_valid (c := cert_99667) (by decide)
theorem prime_99679 : Nat.Prime 99679 := prime_of_valid (c := cert_99679) (by decide)
theorem prime_99689 : Nat.Prime 99689 := prime_of_valid (c := cert_99689) (by decide)
theorem prime_99709 : Nat.Prime 99709 := prime_of_valid (c := cert_99709) (by decide)
theorem prime_99713 : Nat.Prime 99713 := prime_of_valid (c := cert_99713) (by decide)
theorem prime_99721 : Nat.Prime 99721 := prime_of_valid (c := cert_99721) (by decide)
theorem prime_99761 : Nat.Prime 99761 := prime_of_valid (c := cert_99761) (by decide)
theorem prime_99787 : Nat.Prime 99787 := prime_of_valid (c := cert_99787) (by decide)
theorem prime_99793 : Nat.Prime 99793 := prime_of_valid (c := cert_99793) (by decide)
theorem prime_99817 : Nat.Prime 99817 := prime_of_valid (c := cert_99817) (by decide)
theorem prime_99823 : Nat.Prime 99823 := prime_of_valid (c := cert_99823) (by decide)
theorem prime_99829 : Nat.Prime 99829 := prime_of_valid (c := cert_99829) (by decide)
theorem prime_99833 : Nat.Prime 99833 := prime_of_valid (c := cert_99833) (by decide)
theorem prime_99839 : Nat.Prime 99839 := prime_of_valid (c := cert_99839) (by decide)
theorem prime_99859 : Nat.Prime 99859 := prime_of_valid (c := cert_99859) (by decide)
theorem prime_99877 : Nat.Prime 99877 := prime_of_valid (c := cert_99877) (by decide)
theorem prime_99881 : Nat.Prime 99881 := prime_of_valid (c := cert_99881) (by decide)
theorem prime_99901 : Nat.Prime 99901 := prime_of_valid (c := cert_99901) (by decide)
theorem prime_99907 : Nat.Prime 99907 := prime_of_valid (c := cert_99907) (by decide)
theorem prime_99929 : Nat.Prime 99929 := prime_of_valid (c := cert_99929) (by decide)
theorem prime_99961 : Nat.Prime 99961 := prime_of_valid (c := cert_99961) (by decide)
theorem prime_99971 : Nat.Prime 99971 := prime_of_valid (c := cert_99971) (by decide)
theorem prime_99989 : Nat.Prime 99989 := prime_of_valid (c := cert_99989) (by decide)
theorem prime_100003 : Nat.Prime 100003 := prime_of_valid (c := cert_100003) (by decide)
theorem prime_100043 : Nat.Prime 100043 := prime_of_valid (c := cert_100043) (by decide)
theorem prime_100049 : Nat.Prime 100049 := prime_of_valid (c := cert_100049) (by decide)
theorem prime_100057 : Nat.Prime 100057 := prime_of_valid (c := cert_100057) (by decide)
theorem prime_100069 : Nat.Prime 100069 := prime_of_valid (c := cert_100069) (by decide)
theorem prime_100103 : Nat.Prime 100103 := prime_of_valid (c := cert_100103) (by decide)
theorem prime_100109 : Nat.Prime 100109 := prime_of_valid (c := cert_100109) (by decide)
theorem prime_100129 : Nat.Prime 100129 := prime_of_valid (c := cert_100129) (by decide)
theorem prime_100151 : Nat.Prime 100151 := prime_of_valid (c := cert_100151) (by decide)
theorem prime_100169 : Nat.Prime 100169 := prime_of_valid (c := cert_100169) (by decide)
theorem prime_100183 : Nat.Prime 100183 := prime_of_valid (c := cert_100183) (by decide)
theorem prime_100189 : Nat.Prime 100189 := prime_of_valid (c := cert_100189) (by decide)
theorem prime_100193 : Nat.Prime 100193 := prime_of_valid (c := cert_100193) (by decide)
theorem prime_100207 : Nat.Prime 100207 := prime_of_valid (c := cert_100207) (by decide)
theorem prime_100213 : Nat.Prime 100213 := prime_of_valid (c := cert_100213) (by decide)
theorem prime_100237 : Nat.Prime 100237 := prime_of_valid (c := cert_100237) (by decide)
theorem prime_100267 : Nat.Prime 100267 := prime_of_valid (c := cert_100267) (by decide)
theorem prime_100279 : Nat.Prime 100279 := prime_of_valid (c := cert_100279) (by decide)
theorem prime_100291 : Nat.Prime 100291 := prime_of_valid (c := cert_100291) (by decide)
theorem prime_100297 : Nat.Prime 100297 := prime_of_valid (c := cert_100297) (by decide)
theorem prime_100313 : Nat.Prime 100313 := prime_of_valid (c := cert_100313) (by decide)
theorem prime_100333 : Nat.Prime 100333 := prime_of_valid (c := cert_100333) (by decide)
theorem prime_100357 : Nat.Prime 100357 := prime_of_valid (c := cert_100357) (by decide)
theorem prime_100361 : Nat.Prime 100361 := prime_of_valid (c := cert_100361) (by decide)
theorem prime_100363 : Nat.Prime 100363 := prime_of_valid (c := cert_100363) (by decide)
theorem prime_100379 : Nat.Prime 100379 := prime_of_valid (c := cert_100379) (by decide)
theorem prime_100393 : Nat.Prime 100393 := prime_of_valid (c := cert_100393) (by decide)
theorem prime_100403 : Nat.Prime 100403 := prime_of_valid (c := cert_100403) (by decide)
theorem prime_100411 : Nat.Prime 100411 := prime_of_valid (c := cert_100411) (by decide)
theorem prime_100417 : Nat.Prime 100417 := prime_of_valid (c := cert_100417) (by decide)
theorem prime_100469 : Nat.Prime 100469 := prime_of_valid (c := cert_100469) (by decide)
theorem prime_100483 : Nat.Prime 100483 := prime_of_valid (c := cert_100483) (by decide)
theorem prime_100501 : Nat.Prime 100501 := prime_of_valid (c := cert_100501) (by decide)
theorem prime_100517 : Nat.Prime 100517 := prime_of_valid (c := cert_100517) (by decide)
theorem prime_100519 : Nat.Prime 100519 := prime_of_valid (c := cert_100519) (by decide)
theorem prime_100523 : Nat.Prime 100523 := prime_of_valid (c := cert_100523) (by decide)
theorem prime_100537 : Nat.Prime 100537 := prime_of_valid (c := cert_100537) (by decide)
theorem prime_100547 : Nat.Prime 100547 := prime_of_valid (c := cert_100547) (by decide)
theorem prime_100549 : Nat.Prime 100549 := prime_of_valid (c := cert_100549) (by decide)
theorem prime_100559 : Nat.Prime 100559 := prime_of_valid (c := cert_100559) (by decide)
theorem prime_100591 : Nat.Prime 100591 := prime_of_valid (c := cert_100591) (by decide)
theorem prime_100609 : Nat.Prime 100609 := prime_of_valid (c := cert_100609) (by decide)
theorem prime_100613 : Nat.Prime 100613 := prime_of_valid (c := cert_100613) (by decide)
theorem prime_100669 : Nat.Prime 100669 := prime_of_valid (c := cert_100669) (by decide)
theorem prime_100673 : Nat.Prime 100673 := prime_of_valid (c := cert_100673) (by decide)
theorem prime_100699 : Nat.Prime 100699 := prime_of_valid (c := cert_100699) (by decide)
theorem prime_100703 : Nat.Prime 100703 := prime_of_valid (c := cert_100703) (by decide)
theorem prime_100741 : Nat.Prime 100741 := prime_of_valid (c := cert_100741) (by decide)
theorem prime_100787 : Nat.Prime 100787 := prime_of_valid (c := cert_100787) (by decide)
theorem prime_100799 : Nat.Prime 100799 := prime_of_valid (c := cert_100799) (by decide)
theorem prime_100801 : Nat.Prime 100801 := prime_of_valid (c := cert_100801) (by decide)
theorem prime_100811 : Nat.Prime 100811 := prime_of_valid (c := cert_100811) (by decide)
theorem prime_100823 : Nat.Prime 100823 := prime_of_valid (c := cert_100823) (by decide)
theorem prime_100829 : Nat.Prime 100829 := prime_of_valid (c := cert_100829) (by decide)
theorem prime_100907 : Nat.Prime 100907 := prime_of_valid (c := cert_100907) (by decide)
theorem prime_100913 : Nat.Prime 100913 := prime_of_valid (c := cert_100913) (by decide)
theorem prime_100927 : Nat.Prime 100927 := prime_of_valid (c := cert_100927) (by decide)
theorem prime_100931 : Nat.Prime 100931 := prime_of_valid (c := cert_100931) (by decide)
theorem prime_100937 : Nat.Prime 100937 := prime_of_valid (c := cert_100937) (by decide)
theorem prime_100957 : Nat.Prime 100957 := prime_of_valid (c := cert_100957) (by decide)
theorem prime_100987 : Nat.Prime 100987 := prime_of_valid (c := cert_100987) (by decide)
theorem prime_100999 : Nat.Prime 100999 := prime_of_valid (c := cert_100999) (by decide)
theorem prime_101009 : Nat.Prime 101009 := prime_of_valid (c := cert_101009) (by decide)
theorem prime_101021 : Nat.Prime 101021 := prime_of_valid (c := cert_101021) (by decide)
theorem prime_101027 : Nat.Prime 101027 := prime_of_valid (c := cert_101027) (by decide)
theorem prime_101051 : Nat.Prime 101051 := prime_of_valid (c := cert_101051) (by decide)
theorem prime_101063 : Nat.Prime 101063 := prime_of_valid (c := cert_101063) (by decide)
theorem prime_101081 : Nat.Prime 101081 := prime_of_valid (c := cert_101081) (by decide)
theorem prime_101089 : Nat.Prime 101089 := prime_of_valid (c := cert_101089) (by decide)
theorem prime_101107 : Nat.Prime 101107 := prime_of_valid (c := cert_101107) (by decide)
theorem prime_101113 : Nat.Prime 101113 := prime_of_valid (c := cert_101113) (by decide)
theorem prime_101117 : Nat.Prime 101117 := prime_of_valid (c := cert_101117) (by decide)
theorem prime_101141 : Nat.Prime 101141 := prime_of_valid (c := cert_101141) (by decide)
theorem prime_101159 : Nat.Prime 101159 := prime_of_valid (c := cert_101159) (by decide)
theorem prime_101173 : Nat.Prime 101173 := prime_of_valid (c := cert_101173) (by decide)
theorem prime_101183 : Nat.Prime 101183 := prime_of_valid (c := cert_101183) (by decide)
theorem prime_101197 : Nat.Prime 101197 := prime_of_valid (c := cert_101197) (by decide)
theorem prime_101203 : Nat.Prime 101203 := prime_of_valid (c := cert_101203) (by decide)
theorem prime_101207 : Nat.Prime 101207 := prime_of_valid (c := cert_101207) (by decide)
theorem prime_101209 : Nat.Prime 101209 := prime_of_valid (c := cert_101209) (by decide)
theorem prime_101267 : Nat.Prime 101267 := prime_of_valid (c := cert_101267) (by decide)
theorem prime_101273 : Nat.Prime 101273 := prime_of_valid (c := cert_101273) (by decide)
theorem prime_101279 : Nat.Prime 101279 := prime_of_valid (c := cert_101279) (by decide)
theorem prime_101281 : Nat.Prime 101281 := prime_of_valid (c := cert_101281) (by decide)
theorem prime_101287 : Nat.Prime 101287 := prime_of_valid (c := cert_101287) (by decide)
theorem prime_101293 : Nat.Prime 101293 := prime_of_valid (c := cert_101293) (by decide)
theorem prime_101323 : Nat.Prime 101323 := prime_of_valid (c := cert_101323) (by decide)
theorem prime_101333 : Nat.Prime 101333 := prime_of_valid (c := cert_101333) (by decide)
theorem prime_101341 : Nat.Prime 101341 := prime_of_valid (c := cert_101341) (by decide)
theorem prime_101347 : Nat.Prime 101347 := prime_of_valid (c := cert_101347) (by decide)
theorem prime_101359 : Nat.Prime 101359 := prime_of_valid (c := cert_101359) (by decide)
theorem prime_101377 : Nat.Prime 101377 := prime_of_valid (c := cert_101377) (by decide)
theorem prime_101383 : Nat.Prime 101383 := prime_of_valid (c := cert_101383) (by decide)
theorem prime_101399 : Nat.Prime 101399 := prime_of_valid (c := cert_101399) (by decide)
theorem prime_101411 : Nat.Prime 101411 := prime_of_valid (c := cert_101411) (by decide)
theorem prime_101419 : Nat.Prime 101419 := prime_of_valid (c := cert_101419) (by decide)
theorem prime_101429 : Nat.Prime 101429 := prime_of_valid (c := cert_101429) (by decide)
theorem prime_101449 : Nat.Prime 101449 := prime_of_valid (c := cert_101449) (by decide)
theorem prime_101467 : Nat.Prime 101467 := prime_of_valid (c := cert_101467) (by decide)
theorem prime_101477 : Nat.Prime 101477 := prime_of_valid (c := cert_101477) (by decide)
theorem prime_101483 : Nat.Prime 101483 := prime_of_valid (c := cert_101483) (by decide)
theorem prime_101501 : Nat.Prime 101501 := prime_of_valid (c := cert_101501) (by decide)
theorem prime_101503 : Nat.Prime 101503 := prime_of_valid (c := cert_101503) (by decide)
theorem prime_101513 : Nat.Prime 101513 := prime_of_valid (c := cert_101513) (by decide)
theorem prime_101527 : Nat.Prime 101527 := prime_of_valid (c := cert_101527) (by decide)
theorem prime_101531 : Nat.Prime 101531 := prime_of_valid (c := cert_101531) (by decide)
theorem prime_101533 : Nat.Prime 101533 := prime_of_valid (c := cert_101533) (by decide)
theorem prime_101537 : Nat.Prime 101537 := prime_of_valid (c := cert_101537) (by decide)
theorem prime_101561 : Nat.Prime 101561 := prime_of_valid (c := cert_101561) (by decide)
theorem prime_101581 : Nat.Prime 101581 := prime_of_valid (c := cert_101581) (by decide)
theorem prime_101599 : Nat.Prime 101599 := prime_of_valid (c := cert_101599) (by decide)
theorem prime_101603 : Nat.Prime 101603 := prime_of_valid (c := cert_101603) (by decide)
theorem prime_101611 : Nat.Prime 101611 := prime_of_valid (c := cert_101611) (by decide)
theorem prime_101641 : Nat.Prime 101641 := prime_of_valid (c := cert_101641) (by decide)
theorem prime_101663 : Nat.Prime 101663 := prime_of_valid (c := cert_101663) (by decide)
theorem prime_101681 : Nat.Prime 101681 := prime_of_valid (c := cert_101681) (by decide)
theorem prime_101693 : Nat.Prime 101693 := prime_of_valid (c := cert_101693) (by decide)
theorem prime_101701 : Nat.Prime 101701 := prime_of_valid (c := cert_101701) (by decide)
theorem prime_101719 : Nat.Prime 101719 := prime_of_valid (c := cert_101719) (by decide)
theorem prime_101723 : Nat.Prime 101723 := prime_of_valid (c := cert_101723) (by decide)
theorem prime_101737 : Nat.Prime 101737 := prime_of_valid (c := cert_101737) (by decide)
theorem prime_101741 : Nat.Prime 101741 := prime_of_valid (c := cert_101741) (by decide)
theorem prime_101789 : Nat.Prime 101789 := prime_of_valid (c := cert_101789) (by decide)
theorem prime_101797 : Nat.Prime 101797 := prime_of_valid (c := cert_101797) (by decide)
theorem prime_101807 : Nat.Prime 101807 := prime_of_valid (c := cert_101807) (by decide)
theorem prime_101833 : Nat.Prime 101833 := prime_of_valid (c := cert_101833) (by decide)
theorem prime_101837 : Nat.Prime 101837 := prime_of_valid (c := cert_101837) (by decide)
theorem prime_101863 : Nat.Prime 101863 := prime_of_valid (c := cert_101863) (by decide)
theorem prime_101869 : Nat.Prime 101869 := prime_of_valid (c := cert_101869) (by decide)
theorem prime_101873 : Nat.Prime 101873 := prime_of_valid (c := cert_101873) (by decide)
theorem prime_101879 : Nat.Prime 101879 := prime_of_valid (c := cert_101879) (by decide)
theorem prime_101891 : Nat.Prime 101891 := prime_of_valid (c := cert_101891) (by decide)
theorem prime_101917 : Nat.Prime 101917 := prime_of_valid (c := cert_101917) (by decide)
theorem prime_101921 : Nat.Prime 101921 := prime_of_valid (c := cert_101921) (by decide)
theorem prime_101929 : Nat.Prime 101929 := prime_of_valid (c := cert_101929) (by decide)
theorem prime_101939 : Nat.Prime 101939 := prime_of_valid (c := cert_101939) (by decide)
theorem prime_101957 : Nat.Prime 101957 := prime_of_valid (c := cert_101957) (by decide)
theorem prime_101963 : Nat.Prime 101963 := prime_of_valid (c := cert_101963) (by decide)
theorem prime_101977 : Nat.Prime 101977 := prime_of_valid (c := cert_101977) (by decide)
theorem prime_101987 : Nat.Prime 101987 := prime_of_valid (c := cert_101987) (by decide)
theorem prime_101999 : Nat.Prime 101999 := prime_of_valid (c := cert_101999) (by decide)
theorem prime_102001 : Nat.Prime 102001 := prime_of_valid (c := cert_102001) (by decide)
theorem prime_102013 : Nat.Prime 102013 := prime_of_valid (c := cert_102013) (by decide)
theorem prime_102019 : Nat.Prime 102019 := prime_of_valid (c := cert_102019) (by decide)
theorem prime_102023 : Nat.Prime 102023 := prime_of_valid (c := cert_102023) (by decide)
theorem prime_102031 : Nat.Prime 102031 := prime_of_valid (c := cert_102031) (by decide)
theorem prime_102043 : Nat.Prime 102043 := prime_of_valid (c := cert_102043) (by decide)
theorem prime_102071 : Nat.Prime 102071 := prime_of_valid (c := cert_102071) (by decide)
theorem prime_102077 : Nat.Prime 102077 := prime_of_valid (c := cert_102077) (by decide)
theorem prime_102079 : Nat.Prime 102079 := prime_of_valid (c := cert_102079) (by decide)
theorem prime_102101 : Nat.Prime 102101 := prime_of_valid (c := cert_102101) (by decide)
theorem prime_102103 : Nat.Prime 102103 := prime_of_valid (c := cert_102103) (by decide)
theorem prime_102107 : Nat.Prime 102107 := prime_of_valid (c := cert_102107) (by decide)
theorem prime_102121 : Nat.Prime 102121 := prime_of_valid (c := cert_102121) (by decide)
theorem prime_102139 : Nat.Prime 102139 := prime_of_valid (c := cert_102139) (by decide)
theorem prime_102149 : Nat.Prime 102149 := prime_of_valid (c := cert_102149) (by decide)
theorem prime_102161 : Nat.Prime 102161 := prime_of_valid (c := cert_102161) (by decide)
theorem prime_102181 : Nat.Prime 102181 := prime_of_valid (c := cert_102181) (by decide)
theorem prime_102191 : Nat.Prime 102191 := prime_of_valid (c := cert_102191) (by decide)
theorem prime_102203 : Nat.Prime 102203 := prime_of_valid (c := cert_102203) (by decide)
theorem prime_102217 : Nat.Prime 102217 := prime_of_valid (c := cert_102217) (by decide)
theorem prime_102229 : Nat.Prime 102229 := prime_of_valid (c := cert_102229) (by decide)
theorem prime_102251 : Nat.Prime 102251 := prime_of_valid (c := cert_102251) (by decide)
theorem prime_102253 : Nat.Prime 102253 := prime_of_valid (c := cert_102253) (by decide)
theorem prime_102259 : Nat.Prime 102259 := prime_of_valid (c := cert_102259) (by decide)
theorem prime_102293 : Nat.Prime 102293 := prime_of_valid (c := cert_102293) (by decide)
theorem prime_102299 : Nat.Prime 102299 := prime_of_valid (c := cert_102299) (by decide)
theorem prime_102301 : Nat.Prime 102301 := prime_of_valid (c := cert_102301) (by decide)
theorem prime_102329 : Nat.Prime 102329 := prime_of_valid (c := cert_102329) (by decide)
theorem prime_102337 : Nat.Prime 102337 := prime_of_valid (c := cert_102337) (by decide)
theorem prime_102359 : Nat.Prime 102359 := prime_of_valid (c := cert_102359) (by decide)
theorem prime_102397 : Nat.Prime 102397 := prime_of_valid (c := cert_102397) (by decide)
theorem prime_102407 : Nat.Prime 102407 := prime_of_valid (c := cert_102407) (by decide)
theorem prime_102409 : Nat.Prime 102409 := prime_of_valid (c := cert_102409) (by decide)
theorem prime_102433 : Nat.Prime 102433 := prime_of_valid (c := cert_102433) (by decide)
theorem prime_102437 : Nat.Prime 102437 := prime_of_valid (c := cert_102437) (by decide)
theorem prime_102461 : Nat.Prime 102461 := prime_of_valid (c := cert_102461) (by decide)
theorem prime_102481 : Nat.Prime 102481 := prime_of_valid (c := cert_102481) (by decide)
theorem prime_102497 : Nat.Prime 102497 := prime_of_valid (c := cert_102497) (by decide)
theorem prime_102499 : Nat.Prime 102499 := prime_of_valid (c := cert_102499) (by decide)
theorem prime_102503 : Nat.Prime 102503 := prime_of_valid (c := cert_102503) (by decide)
theorem prime_102523 : Nat.Prime 102523 := prime_of_valid (c := cert_102523) (by decide)
theorem prime_102533 : Nat.Prime 102533 := prime_of_valid (c := cert_102533) (by decide)
theorem prime_102539 : Nat.Prime 102539 := prime_of_valid (c := cert_102539) (by decide)
theorem prime_102547 : Nat.Prime 102547 := prime_of_valid (c := cert_102547) (by decide)
theorem prime_102551 : Nat.Prime 102551 := prime_of_valid (c := cert_102551) (by decide)
theorem prime_102563 : Nat.Prime 102563 := prime_of_valid (c := cert_102563) (by decide)
theorem prime_102587 : Nat.Prime 102587 := prime_of_valid (c := cert_102587) (by decide)
theorem prime_102593 : Nat.Prime 102593 := prime_of_valid (c := cert_102593) (by decide)
theorem prime_102607 : Nat.Prime 102607 := prime_of_valid (c := cert_102607) (by decide)
theorem prime_102611 : Nat.Prime 102611 := prime_of_valid (c := cert_102611) (by decide)
theorem prime_102647 : Nat.Prime 102647 := prime_of_valid (c := cert_102647) (by decide)

#print axioms Elkies28.PrattData.prime_102647

end Elkies28.PrattData
