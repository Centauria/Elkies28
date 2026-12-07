import PrattCompact
import pratt.K28P000
import pratt.K28P001
import pratt.K28P002
import pratt.K28P003
import pratt.K28P004

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.PrattData
open Elkies28.PrattCompact

def cert_75269 : Cert := ⟨75269, 2, [(2, 2, cert_2), (31, 1, cert_31), (607, 1, cert_607)]⟩
def cert_75289 : Cert := ⟨75289, 13, [(2, 3, cert_2), (3, 1, cert_3), (3137, 1, cert_3137)]⟩
def cert_75307 : Cert := ⟨75307, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (163, 1, cert_163)]⟩
def cert_75323 : Cert := ⟨75323, 2, [(2, 1, cert_2), (13, 1, cert_13), (2897, 1, cert_2897)]⟩
def cert_75329 : Cert := ⟨75329, 3, [(2, 6, cert_2), (11, 1, cert_11), (107, 1, cert_107)]⟩
def cert_75347 : Cert := ⟨75347, 2, [(2, 1, cert_2), (101, 1, cert_101), (373, 1, cert_373)]⟩
def cert_75353 : Cert := ⟨75353, 3, [(2, 3, cert_2), (9419, 1, cert_9419)]⟩
def cert_75367 : Cert := ⟨75367, 3, [(2, 1, cert_2), (3, 2, cert_3), (53, 1, cert_53), (79, 1, cert_79)]⟩
def cert_75391 : Cert := ⟨75391, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (359, 1, cert_359)]⟩
def cert_75401 : Cert := ⟨75401, 3, [(2, 3, cert_2), (5, 2, cert_5), (13, 1, cert_13), (29, 1, cert_29)]⟩
def cert_75403 : Cert := ⟨75403, 3, [(2, 1, cert_2), (3, 2, cert_3), (59, 1, cert_59), (71, 1, cert_71)]⟩
def cert_75407 : Cert := ⟨75407, 5, [(2, 1, cert_2), (37, 1, cert_37), (1019, 1, cert_1019)]⟩
def cert_75431 : Cert := ⟨75431, 19, [(2, 1, cert_2), (5, 1, cert_5), (19, 1, cert_19), (397, 1, cert_397)]⟩
def cert_75437 : Cert := ⟨75437, 2, [(2, 2, cert_2), (18859, 1, cert_18859)]⟩
def cert_75479 : Cert := ⟨75479, 19, [(2, 1, cert_2), (13, 1, cert_13), (2903, 1, cert_2903)]⟩
def cert_75503 : Cert := ⟨75503, 5, [(2, 1, cert_2), (7, 1, cert_7), (5393, 1, cert_5393)]⟩
def cert_75511 : Cert := ⟨75511, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (839, 1, cert_839)]⟩
def cert_75521 : Cert := ⟨75521, 3, [(2, 8, cert_2), (5, 1, cert_5), (59, 1, cert_59)]⟩
def cert_75533 : Cert := ⟨75533, 2, [(2, 2, cert_2), (23, 1, cert_23), (821, 1, cert_821)]⟩
def cert_75539 : Cert := ⟨75539, 2, [(2, 1, cert_2), (179, 1, cert_179), (211, 1, cert_211)]⟩
def cert_75541 : Cert := ⟨75541, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1259, 1, cert_1259)]⟩
def cert_75553 : Cert := ⟨75553, 5, [(2, 5, cert_2), (3, 1, cert_3), (787, 1, cert_787)]⟩
def cert_75571 : Cert := ⟨75571, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (229, 1, cert_229)]⟩
def cert_75577 : Cert := ⟨75577, 17, [(2, 3, cert_2), (3, 1, cert_3), (47, 1, cert_47), (67, 1, cert_67)]⟩
def cert_75583 : Cert := ⟨75583, 5, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_75611 : Cert := ⟨75611, 2, [(2, 1, cert_2), (5, 1, cert_5), (7561, 1, cert_7561)]⟩
def cert_75617 : Cert := ⟨75617, 3, [(2, 5, cert_2), (17, 1, cert_17), (139, 1, cert_139)]⟩
def cert_75619 : Cert := ⟨75619, 2, [(2, 1, cert_2), (3, 2, cert_3), (4201, 1, cert_4201)]⟩
def cert_75629 : Cert := ⟨75629, 2, [(2, 2, cert_2), (7, 1, cert_7), (37, 1, cert_37), (73, 1, cert_73)]⟩
def cert_75641 : Cert := ⟨75641, 3, [(2, 3, cert_2), (5, 1, cert_5), (31, 1, cert_31), (61, 1, cert_61)]⟩
def cert_75659 : Cert := ⟨75659, 2, [(2, 1, cert_2), (11, 1, cert_11), (19, 1, cert_19), (181, 1, cert_181)]⟩
def cert_75683 : Cert := ⟨75683, 2, [(2, 1, cert_2), (79, 1, cert_79), (479, 1, cert_479)]⟩
def cert_75689 : Cert := ⟨75689, 3, [(2, 3, cert_2), (9461, 1, cert_9461)]⟩
def cert_75707 : Cert := ⟨75707, 2, [(2, 1, cert_2), (37853, 1, cert_37853)]⟩
def cert_75709 : Cert := ⟨75709, 2, [(2, 2, cert_2), (3, 3, cert_3), (701, 1, cert_701)]⟩
def cert_75721 : Cert := ⟨75721, 11, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (631, 1, cert_631)]⟩
def cert_75731 : Cert := ⟨75731, 2, [(2, 1, cert_2), (5, 1, cert_5), (7573, 1, cert_7573)]⟩
def cert_75743 : Cert := ⟨75743, 5, [(2, 1, cert_2), (37871, 1, cert_37871)]⟩
def cert_75767 : Cert := ⟨75767, 5, [(2, 1, cert_2), (43, 1, cert_43), (881, 1, cert_881)]⟩
def cert_75773 : Cert := ⟨75773, 2, [(2, 2, cert_2), (19, 1, cert_19), (997, 1, cert_997)]⟩
def cert_75781 : Cert := ⟨75781, 6, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (421, 1, cert_421)]⟩
def cert_75787 : Cert := ⟨75787, 5, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (743, 1, cert_743)]⟩
def cert_75793 : Cert := ⟨75793, 10, [(2, 4, cert_2), (3, 1, cert_3), (1579, 1, cert_1579)]⟩
def cert_75797 : Cert := ⟨75797, 2, [(2, 2, cert_2), (7, 1, cert_7), (2707, 1, cert_2707)]⟩
def cert_75821 : Cert := ⟨75821, 2, [(2, 2, cert_2), (5, 1, cert_5), (17, 1, cert_17), (223, 1, cert_223)]⟩
def cert_75833 : Cert := ⟨75833, 3, [(2, 3, cert_2), (9479, 1, cert_9479)]⟩
def cert_75853 : Cert := ⟨75853, 5, [(2, 2, cert_2), (3, 2, cert_3), (7, 2, cert_7), (43, 1, cert_43)]⟩
def cert_75883 : Cert := ⟨75883, 2, [(2, 1, cert_2), (3, 1, cert_3), (12647, 1, cert_12647)]⟩
def cert_75913 : Cert := ⟨75913, 5, [(2, 3, cert_2), (3, 1, cert_3), (3163, 1, cert_3163)]⟩
def cert_75931 : Cert := ⟨75931, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2531, 1, cert_2531)]⟩
def cert_75937 : Cert := ⟨75937, 10, [(2, 5, cert_2), (3, 1, cert_3), (7, 1, cert_7), (113, 1, cert_113)]⟩
def cert_75941 : Cert := ⟨75941, 2, [(2, 2, cert_2), (5, 1, cert_5), (3797, 1, cert_3797)]⟩
def cert_75979 : Cert := ⟨75979, 2, [(2, 1, cert_2), (3, 4, cert_3), (7, 1, cert_7), (67, 1, cert_67)]⟩
def cert_75983 : Cert := ⟨75983, 5, [(2, 1, cert_2), (37991, 1, cert_37991)]⟩
def cert_75989 : Cert := ⟨75989, 2, [(2, 2, cert_2), (11, 2, cert_11), (157, 1, cert_157)]⟩
def cert_75991 : Cert := ⟨75991, 11, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (149, 1, cert_149)]⟩
def cert_76001 : Cert := ⟨76001, 3, [(2, 5, cert_2), (5, 3, cert_5), (19, 1, cert_19)]⟩
def cert_76003 : Cert := ⟨76003, 5, [(2, 1, cert_2), (3, 1, cert_3), (53, 1, cert_53), (239, 1, cert_239)]⟩
def cert_76031 : Cert := ⟨76031, 7, [(2, 1, cert_2), (5, 1, cert_5), (7603, 1, cert_7603)]⟩
def cert_76079 : Cert := ⟨76079, 11, [(2, 1, cert_2), (38039, 1, cert_38039)]⟩
def cert_76081 : Cert := ⟨76081, 7, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (317, 1, cert_317)]⟩
def cert_76091 : Cert := ⟨76091, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1087, 1, cert_1087)]⟩
def cert_76099 : Cert := ⟨76099, 7, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (1153, 1, cert_1153)]⟩
def cert_76123 : Cert := ⟨76123, 3, [(2, 1, cert_2), (3, 2, cert_3), (4229, 1, cert_4229)]⟩
def cert_76129 : Cert := ⟨76129, 17, [(2, 5, cert_2), (3, 1, cert_3), (13, 1, cert_13), (61, 1, cert_61)]⟩
def cert_76147 : Cert := ⟨76147, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 3, cert_7), (37, 1, cert_37)]⟩
def cert_76157 : Cert := ⟨76157, 2, [(2, 2, cert_2), (79, 1, cert_79), (241, 1, cert_241)]⟩
def cert_76159 : Cert := ⟨76159, 3, [(2, 1, cert_2), (3, 2, cert_3), (4231, 1, cert_4231)]⟩
def cert_76163 : Cert := ⟨76163, 2, [(2, 1, cert_2), (113, 1, cert_113), (337, 1, cert_337)]⟩
def cert_76207 : Cert := ⟨76207, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (977, 1, cert_977)]⟩
def cert_76213 : Cert := ⟨76213, 5, [(2, 2, cert_2), (3, 2, cert_3), (29, 1, cert_29), (73, 1, cert_73)]⟩
def cert_76243 : Cert := ⟨76243, 3, [(2, 1, cert_2), (3, 1, cert_3), (97, 1, cert_97), (131, 1, cert_131)]⟩
def cert_76249 : Cert := ⟨76249, 7, [(2, 3, cert_2), (3, 3, cert_3), (353, 1, cert_353)]⟩
def cert_76253 : Cert := ⟨76253, 2, [(2, 2, cert_2), (11, 1, cert_11), (1733, 1, cert_1733)]⟩
def cert_76259 : Cert := ⟨76259, 2, [(2, 1, cert_2), (7, 1, cert_7), (13, 1, cert_13), (419, 1, cert_419)]⟩
def cert_76261 : Cert := ⟨76261, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (31, 1, cert_31), (41, 1, cert_41)]⟩
def cert_76283 : Cert := ⟨76283, 2, [(2, 1, cert_2), (43, 1, cert_43), (887, 1, cert_887)]⟩
def cert_76289 : Cert := ⟨76289, 3, [(2, 9, cert_2), (149, 1, cert_149)]⟩
def cert_76303 : Cert := ⟨76303, 3, [(2, 1, cert_2), (3, 5, cert_3), (157, 1, cert_157)]⟩
def cert_76333 : Cert := ⟨76333, 5, [(2, 2, cert_2), (3, 1, cert_3), (6361, 1, cert_6361)]⟩
def cert_76343 : Cert := ⟨76343, 5, [(2, 1, cert_2), (7, 2, cert_7), (19, 1, cert_19), (41, 1, cert_41)]⟩
def cert_76367 : Cert := ⟨76367, 5, [(2, 1, cert_2), (38183, 1, cert_38183)]⟩
def cert_76369 : Cert := ⟨76369, 11, [(2, 4, cert_2), (3, 1, cert_3), (37, 1, cert_37), (43, 1, cert_43)]⟩
def cert_76387 : Cert := ⟨76387, 3, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (439, 1, cert_439)]⟩
def cert_76403 : Cert := ⟨76403, 2, [(2, 1, cert_2), (38201, 1, cert_38201)]⟩
def cert_76421 : Cert := ⟨76421, 3, [(2, 2, cert_2), (5, 1, cert_5), (3821, 1, cert_3821)]⟩
def cert_76423 : Cert := ⟨76423, 5, [(2, 1, cert_2), (3, 1, cert_3), (47, 1, cert_47), (271, 1, cert_271)]⟩
def cert_76441 : Cert := ⟨76441, 11, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 2, cert_7), (13, 1, cert_13)]⟩
def cert_76471 : Cert := ⟨76471, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2549, 1, cert_2549)]⟩
def cert_76481 : Cert := ⟨76481, 3, [(2, 6, cert_2), (5, 1, cert_5), (239, 1, cert_239)]⟩
def cert_76487 : Cert := ⟨76487, 5, [(2, 1, cert_2), (167, 1, cert_167), (229, 1, cert_229)]⟩
def cert_76493 : Cert := ⟨76493, 2, [(2, 2, cert_2), (13, 1, cert_13), (1471, 1, cert_1471)]⟩
def cert_76507 : Cert := ⟨76507, 2, [(2, 1, cert_2), (3, 1, cert_3), (41, 1, cert_41), (311, 1, cert_311)]⟩
def cert_76511 : Cert := ⟨76511, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1093, 1, cert_1093)]⟩
def cert_76519 : Cert := ⟨76519, 3, [(2, 1, cert_2), (3, 3, cert_3), (13, 1, cert_13), (109, 1, cert_109)]⟩
def cert_76537 : Cert := ⟨76537, 5, [(2, 3, cert_2), (3, 2, cert_3), (1063, 1, cert_1063)]⟩
def cert_76543 : Cert := ⟨76543, 3, [(2, 1, cert_2), (3, 1, cert_3), (12757, 1, cert_12757)]⟩
def cert_76579 : Cert := ⟨76579, 14, [(2, 1, cert_2), (3, 1, cert_3), (12763, 1, cert_12763)]⟩
def cert_76597 : Cert := ⟨76597, 7, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (491, 1, cert_491)]⟩
def cert_76607 : Cert := ⟨76607, 5, [(2, 1, cert_2), (38303, 1, cert_38303)]⟩
def cert_76631 : Cert := ⟨76631, 7, [(2, 1, cert_2), (5, 1, cert_5), (79, 1, cert_79), (97, 1, cert_97)]⟩
def cert_76649 : Cert := ⟨76649, 6, [(2, 3, cert_2), (11, 1, cert_11), (13, 1, cert_13), (67, 1, cert_67)]⟩
def cert_76667 : Cert := ⟨76667, 2, [(2, 1, cert_2), (38333, 1, cert_38333)]⟩
def cert_76673 : Cert := ⟨76673, 3, [(2, 7, cert_2), (599, 1, cert_599)]⟩
def cert_76679 : Cert := ⟨76679, 7, [(2, 1, cert_2), (7, 1, cert_7), (5477, 1, cert_5477)]⟩
def cert_76717 : Cert := ⟨76717, 2, [(2, 2, cert_2), (3, 2, cert_3), (2131, 1, cert_2131)]⟩
def cert_76733 : Cert := ⟨76733, 2, [(2, 2, cert_2), (19183, 1, cert_19183)]⟩
def cert_76757 : Cert := ⟨76757, 2, [(2, 2, cert_2), (31, 1, cert_31), (619, 1, cert_619)]⟩
def cert_76771 : Cert := ⟨76771, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (853, 1, cert_853)]⟩
def cert_76777 : Cert := ⟨76777, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (457, 1, cert_457)]⟩
def cert_76781 : Cert := ⟨76781, 2, [(2, 2, cert_2), (5, 1, cert_5), (11, 1, cert_11), (349, 1, cert_349)]⟩
def cert_76819 : Cert := ⟨76819, 7, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (31, 1, cert_31), (59, 1, cert_59)]⟩
def cert_76829 : Cert := ⟨76829, 2, [(2, 2, cert_2), (19207, 1, cert_19207)]⟩
def cert_76831 : Cert := ⟨76831, 29, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (197, 1, cert_197)]⟩
def cert_76837 : Cert := ⟨76837, 5, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (337, 1, cert_337)]⟩
def cert_76847 : Cert := ⟨76847, 5, [(2, 1, cert_2), (7, 1, cert_7), (11, 1, cert_11), (499, 1, cert_499)]⟩
def cert_76871 : Cert := ⟨76871, 7, [(2, 1, cert_2), (5, 1, cert_5), (7687, 1, cert_7687)]⟩
def cert_76873 : Cert := ⟨76873, 10, [(2, 3, cert_2), (3, 1, cert_3), (3203, 1, cert_3203)]⟩
def cert_76907 : Cert := ⟨76907, 2, [(2, 1, cert_2), (38453, 1, cert_38453)]⟩
def cert_76919 : Cert := ⟨76919, 13, [(2, 1, cert_2), (38459, 1, cert_38459)]⟩
def cert_76943 : Cert := ⟨76943, 10, [(2, 1, cert_2), (17, 1, cert_17), (31, 1, cert_31), (73, 1, cert_73)]⟩
def cert_76949 : Cert := ⟨76949, 2, [(2, 2, cert_2), (19237, 1, cert_19237)]⟩
def cert_76963 : Cert := ⟨76963, 3, [(2, 1, cert_2), (3, 1, cert_3), (101, 1, cert_101), (127, 1, cert_127)]⟩
def cert_76991 : Cert := ⟨76991, 13, [(2, 1, cert_2), (5, 1, cert_5), (7699, 1, cert_7699)]⟩
def cert_77003 : Cert := ⟨77003, 2, [(2, 1, cert_2), (38501, 1, cert_38501)]⟩
def cert_77017 : Cert := ⟨77017, 7, [(2, 3, cert_2), (3, 1, cert_3), (3209, 1, cert_3209)]⟩
def cert_77023 : Cert := ⟨77023, 3, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (389, 1, cert_389)]⟩
def cert_77029 : Cert := ⟨77029, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 2, cert_7), (131, 1, cert_131)]⟩
def cert_77041 : Cert := ⟨77041, 7, [(2, 4, cert_2), (3, 2, cert_3), (5, 1, cert_5), (107, 1, cert_107)]⟩
def cert_77069 : Cert := ⟨77069, 2, [(2, 2, cert_2), (19267, 1, cert_19267)]⟩
def cert_77081 : Cert := ⟨77081, 3, [(2, 3, cert_2), (5, 1, cert_5), (41, 1, cert_41), (47, 1, cert_47)]⟩
def cert_77093 : Cert := ⟨77093, 2, [(2, 2, cert_2), (19273, 1, cert_19273)]⟩
def cert_77101 : Cert := ⟨77101, 7, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (257, 1, cert_257)]⟩
def cert_77137 : Cert := ⟨77137, 13, [(2, 4, cert_2), (3, 1, cert_3), (1607, 1, cert_1607)]⟩
def cert_77141 : Cert := ⟨77141, 3, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (19, 1, cert_19), (29, 1, cert_29)]⟩
def cert_77153 : Cert := ⟨77153, 3, [(2, 5, cert_2), (2411, 1, cert_2411)]⟩
def cert_77167 : Cert := ⟨77167, 21, [(2, 1, cert_2), (3, 3, cert_3), (1429, 1, cert_1429)]⟩
def cert_77171 : Cert := ⟨77171, 2, [(2, 1, cert_2), (5, 1, cert_5), (7717, 1, cert_7717)]⟩
def cert_77191 : Cert := ⟨77191, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (31, 1, cert_31), (83, 1, cert_83)]⟩
def cert_77201 : Cert := ⟨77201, 3, [(2, 4, cert_2), (5, 2, cert_5), (193, 1, cert_193)]⟩
def cert_77213 : Cert := ⟨77213, 2, [(2, 2, cert_2), (97, 1, cert_97), (199, 1, cert_199)]⟩
def cert_77237 : Cert := ⟨77237, 2, [(2, 2, cert_2), (19309, 1, cert_19309)]⟩
def cert_77239 : Cert := ⟨77239, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (613, 1, cert_613)]⟩
def cert_77243 : Cert := ⟨77243, 2, [(2, 1, cert_2), (11, 1, cert_11), (3511, 1, cert_3511)]⟩
def cert_77261 : Cert := ⟨77261, 2, [(2, 2, cert_2), (5, 1, cert_5), (3863, 1, cert_3863)]⟩
def cert_77263 : Cert := ⟨77263, 5, [(2, 1, cert_2), (3, 1, cert_3), (79, 1, cert_79), (163, 1, cert_163)]⟩
def cert_77267 : Cert := ⟨77267, 2, [(2, 1, cert_2), (7, 1, cert_7), (5519, 1, cert_5519)]⟩
def cert_77269 : Cert := ⟨77269, 2, [(2, 2, cert_2), (3, 1, cert_3), (47, 1, cert_47), (137, 1, cert_137)]⟩
def cert_77279 : Cert := ⟨77279, 11, [(2, 1, cert_2), (38639, 1, cert_38639)]⟩
def cert_77291 : Cert := ⟨77291, 2, [(2, 1, cert_2), (5, 1, cert_5), (59, 1, cert_59), (131, 1, cert_131)]⟩
def cert_77317 : Cert := ⟨77317, 2, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (379, 1, cert_379)]⟩
def cert_77323 : Cert := ⟨77323, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (263, 1, cert_263)]⟩
def cert_77347 : Cert := ⟨77347, 3, [(2, 1, cert_2), (3, 2, cert_3), (4297, 1, cert_4297)]⟩
def cert_77351 : Cert := ⟨77351, 14, [(2, 1, cert_2), (5, 2, cert_5), (7, 1, cert_7), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_77359 : Cert := ⟨77359, 3, [(2, 1, cert_2), (3, 1, cert_3), (12893, 1, cert_12893)]⟩
def cert_77369 : Cert := ⟨77369, 3, [(2, 3, cert_2), (19, 1, cert_19), (509, 1, cert_509)]⟩
def cert_77377 : Cert := ⟨77377, 5, [(2, 6, cert_2), (3, 1, cert_3), (13, 1, cert_13), (31, 1, cert_31)]⟩
def cert_77383 : Cert := ⟨77383, 3, [(2, 1, cert_2), (3, 3, cert_3), (1433, 1, cert_1433)]⟩
def cert_77417 : Cert := ⟨77417, 3, [(2, 3, cert_2), (9677, 1, cert_9677)]⟩
def cert_77419 : Cert := ⟨77419, 2, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (17, 1, cert_17), (23, 1, cert_23)]⟩
def cert_77431 : Cert := ⟨77431, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (29, 1, cert_29), (89, 1, cert_89)]⟩
def cert_77447 : Cert := ⟨77447, 5, [(2, 1, cert_2), (38723, 1, cert_38723)]⟩
def cert_77471 : Cert := ⟨77471, 7, [(2, 1, cert_2), (5, 1, cert_5), (61, 1, cert_61), (127, 1, cert_127)]⟩
def cert_77477 : Cert := ⟨77477, 2, [(2, 2, cert_2), (7, 1, cert_7), (2767, 1, cert_2767)]⟩
def cert_77479 : Cert := ⟨77479, 6, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (349, 1, cert_349)]⟩
def cert_77489 : Cert := ⟨77489, 3, [(2, 4, cert_2), (29, 1, cert_29), (167, 1, cert_167)]⟩
def cert_77491 : Cert := ⟨77491, 3, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (7, 1, cert_7), (41, 1, cert_41)]⟩
def cert_77509 : Cert := ⟨77509, 2, [(2, 2, cert_2), (3, 2, cert_3), (2153, 1, cert_2153)]⟩
def cert_77513 : Cert := ⟨77513, 3, [(2, 3, cert_2), (9689, 1, cert_9689)]⟩
def cert_77521 : Cert := ⟨77521, 7, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_77527 : Cert := ⟨77527, 5, [(2, 1, cert_2), (3, 2, cert_3), (59, 1, cert_59), (73, 1, cert_73)]⟩
def cert_77543 : Cert := ⟨77543, 5, [(2, 1, cert_2), (137, 1, cert_137), (283, 1, cert_283)]⟩
def cert_77549 : Cert := ⟨77549, 2, [(2, 2, cert_2), (19387, 1, cert_19387)]⟩
def cert_77551 : Cert := ⟨77551, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (11, 1, cert_11), (47, 1, cert_47)]⟩
def cert_77557 : Cert := ⟨77557, 5, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (281, 1, cert_281)]⟩
def cert_77563 : Cert := ⟨77563, 2, [(2, 1, cert_2), (3, 2, cert_3), (31, 1, cert_31), (139, 1, cert_139)]⟩
def cert_77569 : Cert := ⟨77569, 13, [(2, 8, cert_2), (3, 1, cert_3), (101, 1, cert_101)]⟩
def cert_77587 : Cert := ⟨77587, 2, [(2, 1, cert_2), (3, 1, cert_3), (67, 1, cert_67), (193, 1, cert_193)]⟩
def cert_77611 : Cert := ⟨77611, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (199, 1, cert_199)]⟩
def cert_77621 : Cert := ⟨77621, 2, [(2, 2, cert_2), (5, 1, cert_5), (3881, 1, cert_3881)]⟩
def cert_77641 : Cert := ⟨77641, 13, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (647, 1, cert_647)]⟩
def cert_77647 : Cert := ⟨77647, 3, [(2, 1, cert_2), (3, 1, cert_3), (12941, 1, cert_12941)]⟩
def cert_77659 : Cert := ⟨77659, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (43, 2, cert_43)]⟩
def cert_77681 : Cert := ⟨77681, 3, [(2, 4, cert_2), (5, 1, cert_5), (971, 1, cert_971)]⟩
def cert_77687 : Cert := ⟨77687, 5, [(2, 1, cert_2), (7, 1, cert_7), (31, 1, cert_31), (179, 1, cert_179)]⟩
def cert_77699 : Cert := ⟨77699, 2, [(2, 1, cert_2), (53, 1, cert_53), (733, 1, cert_733)]⟩
def cert_77711 : Cert := ⟨77711, 14, [(2, 1, cert_2), (5, 1, cert_5), (19, 1, cert_19), (409, 1, cert_409)]⟩
def cert_77713 : Cert := ⟨77713, 7, [(2, 4, cert_2), (3, 1, cert_3), (1619, 1, cert_1619)]⟩
def cert_77719 : Cert := ⟨77719, 6, [(2, 1, cert_2), (3, 1, cert_3), (12953, 1, cert_12953)]⟩
def cert_77723 : Cert := ⟨77723, 2, [(2, 1, cert_2), (38861, 1, cert_38861)]⟩
def cert_77731 : Cert := ⟨77731, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2591, 1, cert_2591)]⟩
def cert_77743 : Cert := ⟨77743, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (617, 1, cert_617)]⟩
def cert_77747 : Cert := ⟨77747, 2, [(2, 1, cert_2), (38873, 1, cert_38873)]⟩
def cert_77761 : Cert := ⟨77761, 11, [(2, 6, cert_2), (3, 5, cert_3), (5, 1, cert_5)]⟩
def cert_77773 : Cert := ⟨77773, 2, [(2, 2, cert_2), (3, 1, cert_3), (6481, 1, cert_6481)]⟩
def cert_77783 : Cert := ⟨77783, 5, [(2, 1, cert_2), (38891, 1, cert_38891)]⟩
def cert_77797 : Cert := ⟨77797, 5, [(2, 2, cert_2), (3, 2, cert_3), (2161, 1, cert_2161)]⟩
def cert_77801 : Cert := ⟨77801, 7, [(2, 3, cert_2), (5, 2, cert_5), (389, 1, cert_389)]⟩
def cert_77813 : Cert := ⟨77813, 2, [(2, 2, cert_2), (7, 2, cert_7), (397, 1, cert_397)]⟩
def cert_77839 : Cert := ⟨77839, 3, [(2, 1, cert_2), (3, 1, cert_3), (12973, 1, cert_12973)]⟩
def cert_77849 : Cert := ⟨77849, 3, [(2, 3, cert_2), (37, 1, cert_37), (263, 1, cert_263)]⟩
def cert_77863 : Cert := ⟨77863, 5, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (683, 1, cert_683)]⟩
def cert_77867 : Cert := ⟨77867, 2, [(2, 1, cert_2), (38933, 1, cert_38933)]⟩
def cert_77893 : Cert := ⟨77893, 2, [(2, 2, cert_2), (3, 1, cert_3), (6491, 1, cert_6491)]⟩
def cert_77929 : Cert := ⟨77929, 14, [(2, 3, cert_2), (3, 1, cert_3), (17, 1, cert_17), (191, 1, cert_191)]⟩
def cert_77933 : Cert := ⟨77933, 2, [(2, 2, cert_2), (19483, 1, cert_19483)]⟩
def cert_77951 : Cert := ⟨77951, 11, [(2, 1, cert_2), (5, 2, cert_5), (1559, 1, cert_1559)]⟩
def cert_77969 : Cert := ⟨77969, 3, [(2, 4, cert_2), (11, 1, cert_11), (443, 1, cert_443)]⟩
def cert_77977 : Cert := ⟨77977, 5, [(2, 3, cert_2), (3, 3, cert_3), (19, 2, cert_19)]⟩
def cert_77983 : Cert := ⟨77983, 3, [(2, 1, cert_2), (3, 1, cert_3), (41, 1, cert_41), (317, 1, cert_317)]⟩
def cert_77999 : Cert := ⟨77999, 11, [(2, 1, cert_2), (59, 1, cert_59), (661, 1, cert_661)]⟩
def cert_78007 : Cert := ⟨78007, 3, [(2, 1, cert_2), (3, 1, cert_3), (13001, 1, cert_13001)]⟩
def cert_78017 : Cert := ⟨78017, 3, [(2, 6, cert_2), (23, 1, cert_23), (53, 1, cert_53)]⟩
def cert_78031 : Cert := ⟨78031, 7, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (17, 2, cert_17)]⟩
def cert_78041 : Cert := ⟨78041, 3, [(2, 3, cert_2), (5, 1, cert_5), (1951, 1, cert_1951)]⟩
def cert_78049 : Cert := ⟨78049, 7, [(2, 5, cert_2), (3, 2, cert_3), (271, 1, cert_271)]⟩
def cert_78059 : Cert := ⟨78059, 2, [(2, 1, cert_2), (31, 1, cert_31), (1259, 1, cert_1259)]⟩
def cert_78079 : Cert := ⟨78079, 12, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (13, 2, cert_13)]⟩
def cert_78101 : Cert := ⟨78101, 2, [(2, 2, cert_2), (5, 2, cert_5), (11, 1, cert_11), (71, 1, cert_71)]⟩
def cert_78121 : Cert := ⟨78121, 11, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (31, 1, cert_31)]⟩
def cert_78139 : Cert := ⟨78139, 3, [(2, 1, cert_2), (3, 3, cert_3), (1447, 1, cert_1447)]⟩
def cert_78157 : Cert := ⟨78157, 6, [(2, 2, cert_2), (3, 2, cert_3), (13, 1, cert_13), (167, 1, cert_167)]⟩
def cert_78163 : Cert := ⟨78163, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1861, 1, cert_1861)]⟩
def cert_78167 : Cert := ⟨78167, 5, [(2, 1, cert_2), (11, 2, cert_11), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_78173 : Cert := ⟨78173, 2, [(2, 2, cert_2), (19543, 1, cert_19543)]⟩
def cert_78179 : Cert := ⟨78179, 2, [(2, 1, cert_2), (39089, 1, cert_39089)]⟩
def cert_78191 : Cert := ⟨78191, 11, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1117, 1, cert_1117)]⟩
def cert_78193 : Cert := ⟨78193, 5, [(2, 4, cert_2), (3, 3, cert_3), (181, 1, cert_181)]⟩
def cert_78203 : Cert := ⟨78203, 2, [(2, 1, cert_2), (61, 1, cert_61), (641, 1, cert_641)]⟩
def cert_78233 : Cert := ⟨78233, 3, [(2, 3, cert_2), (7, 1, cert_7), (11, 1, cert_11), (127, 1, cert_127)]⟩
def cert_78241 : Cert := ⟨78241, 19, [(2, 5, cert_2), (3, 1, cert_3), (5, 1, cert_5), (163, 1, cert_163)]⟩
def cert_78259 : Cert := ⟨78259, 2, [(2, 1, cert_2), (3, 1, cert_3), (13043, 1, cert_13043)]⟩
def cert_78277 : Cert := ⟨78277, 6, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (593, 1, cert_593)]⟩
def cert_78283 : Cert := ⟨78283, 3, [(2, 1, cert_2), (3, 2, cert_3), (4349, 1, cert_4349)]⟩
def cert_78301 : Cert := ⟨78301, 6, [(2, 2, cert_2), (3, 3, cert_3), (5, 2, cert_5), (29, 1, cert_29)]⟩
def cert_78307 : Cert := ⟨78307, 2, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (421, 1, cert_421)]⟩
def cert_78311 : Cert := ⟨78311, 14, [(2, 1, cert_2), (5, 1, cert_5), (41, 1, cert_41), (191, 1, cert_191)]⟩
def cert_78317 : Cert := ⟨78317, 2, [(2, 2, cert_2), (7, 1, cert_7), (2797, 1, cert_2797)]⟩
def cert_78341 : Cert := ⟨78341, 2, [(2, 2, cert_2), (5, 1, cert_5), (3917, 1, cert_3917)]⟩
def cert_78347 : Cert := ⟨78347, 2, [(2, 1, cert_2), (43, 1, cert_43), (911, 1, cert_911)]⟩
def cert_78367 : Cert := ⟨78367, 5, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (353, 1, cert_353)]⟩
def cert_78401 : Cert := ⟨78401, 13, [(2, 6, cert_2), (5, 2, cert_5), (7, 2, cert_7)]⟩
def cert_78427 : Cert := ⟨78427, 3, [(2, 1, cert_2), (3, 2, cert_3), (4357, 1, cert_4357)]⟩
def cert_78437 : Cert := ⟨78437, 2, [(2, 2, cert_2), (19609, 1, cert_19609)]⟩
def cert_78479 : Cert := ⟨78479, 7, [(2, 1, cert_2), (39239, 1, cert_39239)]⟩
def cert_78487 : Cert := ⟨78487, 3, [(2, 1, cert_2), (3, 1, cert_3), (103, 1, cert_103), (127, 1, cert_127)]⟩
def cert_78497 : Cert := ⟨78497, 3, [(2, 5, cert_2), (11, 1, cert_11), (223, 1, cert_223)]⟩
def cert_78509 : Cert := ⟨78509, 3, [(2, 2, cert_2), (19, 1, cert_19), (1033, 1, cert_1033)]⟩
def cert_78511 : Cert := ⟨78511, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2617, 1, cert_2617)]⟩
def cert_78517 : Cert := ⟨78517, 2, [(2, 2, cert_2), (3, 3, cert_3), (727, 1, cert_727)]⟩
def cert_78539 : Cert := ⟨78539, 2, [(2, 1, cert_2), (107, 1, cert_107), (367, 1, cert_367)]⟩
def cert_78553 : Cert := ⟨78553, 5, [(2, 3, cert_2), (3, 2, cert_3), (1091, 1, cert_1091)]⟩
def cert_78569 : Cert := ⟨78569, 3, [(2, 3, cert_2), (7, 1, cert_7), (23, 1, cert_23), (61, 1, cert_61)]⟩
def cert_78571 : Cert := ⟨78571, 2, [(2, 1, cert_2), (3, 4, cert_3), (5, 1, cert_5), (97, 1, cert_97)]⟩
def cert_78583 : Cert := ⟨78583, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1871, 1, cert_1871)]⟩
def cert_78593 : Cert := ⟨78593, 3, [(2, 8, cert_2), (307, 1, cert_307)]⟩
def cert_78607 : Cert := ⟨78607, 3, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (397, 1, cert_397)]⟩
def cert_78623 : Cert := ⟨78623, 5, [(2, 1, cert_2), (19, 1, cert_19), (2069, 1, cert_2069)]⟩
def cert_78643 : Cert := ⟨78643, 11, [(2, 1, cert_2), (3, 2, cert_3), (17, 1, cert_17), (257, 1, cert_257)]⟩
def cert_78649 : Cert := ⟨78649, 11, [(2, 3, cert_2), (3, 1, cert_3), (29, 1, cert_29), (113, 1, cert_113)]⟩
def cert_78653 : Cert := ⟨78653, 3, [(2, 2, cert_2), (7, 1, cert_7), (53, 2, cert_53)]⟩
def cert_78691 : Cert := ⟨78691, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (43, 1, cert_43), (61, 1, cert_61)]⟩
def cert_78707 : Cert := ⟨78707, 2, [(2, 1, cert_2), (23, 1, cert_23), (29, 1, cert_29), (59, 1, cert_59)]⟩
def cert_78721 : Cert := ⟨78721, 7, [(2, 7, cert_2), (3, 1, cert_3), (5, 1, cert_5), (41, 1, cert_41)]⟩
def cert_78737 : Cert := ⟨78737, 3, [(2, 4, cert_2), (7, 1, cert_7), (19, 1, cert_19), (37, 1, cert_37)]⟩
def cert_78779 : Cert := ⟨78779, 2, [(2, 1, cert_2), (7, 1, cert_7), (17, 1, cert_17), (331, 1, cert_331)]⟩
def cert_78781 : Cert := ⟨78781, 10, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (101, 1, cert_101)]⟩
def cert_78797 : Cert := ⟨78797, 2, [(2, 2, cert_2), (19699, 1, cert_19699)]⟩
def cert_78823 : Cert := ⟨78823, 3, [(2, 1, cert_2), (3, 2, cert_3), (29, 1, cert_29), (151, 1, cert_151)]⟩
def cert_78839 : Cert := ⟨78839, 13, [(2, 1, cert_2), (39419, 1, cert_39419)]⟩
def cert_78853 : Cert := ⟨78853, 5, [(2, 2, cert_2), (3, 1, cert_3), (6571, 1, cert_6571)]⟩
def cert_78857 : Cert := ⟨78857, 3, [(2, 3, cert_2), (9857, 1, cert_9857)]⟩
def cert_78877 : Cert := ⟨78877, 2, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (313, 1, cert_313)]⟩
def cert_78887 : Cert := ⟨78887, 5, [(2, 1, cert_2), (39443, 1, cert_39443)]⟩
def cert_78889 : Cert := ⟨78889, 11, [(2, 3, cert_2), (3, 1, cert_3), (19, 1, cert_19), (173, 1, cert_173)]⟩
def cert_78901 : Cert := ⟨78901, 10, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (263, 1, cert_263)]⟩
def cert_78919 : Cert := ⟨78919, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1879, 1, cert_1879)]⟩
def cert_78941 : Cert := ⟨78941, 2, [(2, 2, cert_2), (5, 1, cert_5), (3947, 1, cert_3947)]⟩
def cert_78977 : Cert := ⟨78977, 3, [(2, 7, cert_2), (617, 1, cert_617)]⟩
def cert_78989 : Cert := ⟨78989, 2, [(2, 2, cert_2), (7, 2, cert_7), (13, 1, cert_13), (31, 1, cert_31)]⟩
def cert_79031 : Cert := ⟨79031, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1129, 1, cert_1129)]⟩
def cert_79039 : Cert := ⟨79039, 6, [(2, 1, cert_2), (3, 2, cert_3), (4391, 1, cert_4391)]⟩
def cert_79043 : Cert := ⟨79043, 2, [(2, 1, cert_2), (39521, 1, cert_39521)]⟩
def cert_79063 : Cert := ⟨79063, 5, [(2, 1, cert_2), (3, 1, cert_3), (13177, 1, cert_13177)]⟩
def cert_79087 : Cert := ⟨79087, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (269, 1, cert_269)]⟩
def cert_79103 : Cert := ⟨79103, 5, [(2, 1, cert_2), (39551, 1, cert_39551)]⟩
def cert_79111 : Cert := ⟨79111, 6, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (293, 1, cert_293)]⟩
def cert_79133 : Cert := ⟨79133, 2, [(2, 2, cert_2), (73, 1, cert_73), (271, 1, cert_271)]⟩
def cert_79147 : Cert := ⟨79147, 2, [(2, 1, cert_2), (3, 2, cert_3), (4397, 1, cert_4397)]⟩
def cert_79151 : Cert := ⟨79151, 13, [(2, 1, cert_2), (5, 2, cert_5), (1583, 1, cert_1583)]⟩
def cert_79159 : Cert := ⟨79159, 3, [(2, 1, cert_2), (3, 1, cert_3), (79, 1, cert_79), (167, 1, cert_167)]⟩
def cert_79181 : Cert := ⟨79181, 2, [(2, 2, cert_2), (5, 1, cert_5), (37, 1, cert_37), (107, 1, cert_107)]⟩
def cert_79187 : Cert := ⟨79187, 5, [(2, 1, cert_2), (17, 2, cert_17), (137, 1, cert_137)]⟩
def cert_79193 : Cert := ⟨79193, 3, [(2, 3, cert_2), (19, 1, cert_19), (521, 1, cert_521)]⟩
def cert_79201 : Cert := ⟨79201, 13, [(2, 5, cert_2), (3, 2, cert_3), (5, 2, cert_5), (11, 1, cert_11)]⟩
def cert_79229 : Cert := ⟨79229, 2, [(2, 2, cert_2), (29, 1, cert_29), (683, 1, cert_683)]⟩
def cert_79231 : Cert := ⟨79231, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (19, 1, cert_19), (139, 1, cert_139)]⟩
def cert_79259 : Cert := ⟨79259, 2, [(2, 1, cert_2), (23, 1, cert_23), (1723, 1, cert_1723)]⟩
def cert_79273 : Cert := ⟨79273, 5, [(2, 3, cert_2), (3, 3, cert_3), (367, 1, cert_367)]⟩
def cert_79279 : Cert := ⟨79279, 3, [(2, 1, cert_2), (3, 1, cert_3), (73, 1, cert_73), (181, 1, cert_181)]⟩
def cert_79283 : Cert := ⟨79283, 2, [(2, 1, cert_2), (7, 2, cert_7), (809, 1, cert_809)]⟩
def cert_79309 : Cert := ⟨79309, 2, [(2, 2, cert_2), (3, 2, cert_3), (2203, 1, cert_2203)]⟩
def cert_79319 : Cert := ⟨79319, 7, [(2, 1, cert_2), (39659, 1, cert_39659)]⟩
def cert_79333 : Cert := ⟨79333, 5, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (601, 1, cert_601)]⟩
def cert_79337 : Cert := ⟨79337, 3, [(2, 3, cert_2), (47, 1, cert_47), (211, 1, cert_211)]⟩
def cert_79349 : Cert := ⟨79349, 2, [(2, 2, cert_2), (83, 1, cert_83), (239, 1, cert_239)]⟩
def cert_79357 : Cert := ⟨79357, 7, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (389, 1, cert_389)]⟩
def cert_79367 : Cert := ⟨79367, 5, [(2, 1, cert_2), (7, 1, cert_7), (5669, 1, cert_5669)]⟩
def cert_79379 : Cert := ⟨79379, 2, [(2, 1, cert_2), (13, 1, cert_13), (43, 1, cert_43), (71, 1, cert_71)]⟩
def cert_79393 : Cert := ⟨79393, 5, [(2, 5, cert_2), (3, 1, cert_3), (827, 1, cert_827)]⟩
def cert_79397 : Cert := ⟨79397, 2, [(2, 2, cert_2), (23, 1, cert_23), (863, 1, cert_863)]⟩
def cert_79411 : Cert := ⟨79411, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2647, 1, cert_2647)]⟩
def cert_79423 : Cert := ⟨79423, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (31, 1, cert_31), (61, 1, cert_61)]⟩
def cert_79427 : Cert := ⟨79427, 2, [(2, 1, cert_2), (151, 1, cert_151), (263, 1, cert_263)]⟩
def cert_79433 : Cert := ⟨79433, 3, [(2, 3, cert_2), (9929, 1, cert_9929)]⟩
def cert_79493 : Cert := ⟨79493, 5, [(2, 2, cert_2), (7, 1, cert_7), (17, 1, cert_17), (167, 1, cert_167)]⟩
def cert_79537 : Cert := ⟨79537, 7, [(2, 4, cert_2), (3, 1, cert_3), (1657, 1, cert_1657)]⟩
def cert_79559 : Cert := ⟨79559, 7, [(2, 1, cert_2), (39779, 1, cert_39779)]⟩
def cert_79561 : Cert := ⟨79561, 7, [(2, 3, cert_2), (3, 2, cert_3), (5, 1, cert_5), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_79579 : Cert := ⟨79579, 10, [(2, 1, cert_2), (3, 2, cert_3), (4421, 1, cert_4421)]⟩
def cert_79589 : Cert := ⟨79589, 2, [(2, 2, cert_2), (101, 1, cert_101), (197, 1, cert_197)]⟩
def cert_79601 : Cert := ⟨79601, 3, [(2, 4, cert_2), (5, 2, cert_5), (199, 1, cert_199)]⟩
def cert_79609 : Cert := ⟨79609, 14, [(2, 3, cert_2), (3, 1, cert_3), (31, 1, cert_31), (107, 1, cert_107)]⟩
def cert_79613 : Cert := ⟨79613, 2, [(2, 2, cert_2), (13, 1, cert_13), (1531, 1, cert_1531)]⟩
def cert_79621 : Cert := ⟨79621, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1327, 1, cert_1327)]⟩
def cert_79627 : Cert := ⟨79627, 3, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (577, 1, cert_577)]⟩
def cert_79631 : Cert := ⟨79631, 13, [(2, 1, cert_2), (5, 1, cert_5), (7963, 1, cert_7963)]⟩
def cert_79633 : Cert := ⟨79633, 13, [(2, 4, cert_2), (3, 2, cert_3), (7, 1, cert_7), (79, 1, cert_79)]⟩
def cert_79657 : Cert := ⟨79657, 5, [(2, 3, cert_2), (3, 1, cert_3), (3319, 1, cert_3319)]⟩
def cert_79669 : Cert := ⟨79669, 10, [(2, 2, cert_2), (3, 2, cert_3), (2213, 1, cert_2213)]⟩
def cert_79687 : Cert := ⟨79687, 3, [(2, 1, cert_2), (3, 2, cert_3), (19, 1, cert_19), (233, 1, cert_233)]⟩
def cert_79691 : Cert := ⟨79691, 10, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (613, 1, cert_613)]⟩
def cert_79693 : Cert := ⟨79693, 5, [(2, 2, cert_2), (3, 1, cert_3), (29, 1, cert_29), (229, 1, cert_229)]⟩
def cert_79757 : Cert := ⟨79757, 2, [(2, 2, cert_2), (127, 1, cert_127), (157, 1, cert_157)]⟩
def cert_79769 : Cert := ⟨79769, 3, [(2, 3, cert_2), (13, 2, cert_13), (59, 1, cert_59)]⟩
def cert_79801 : Cert := ⟨79801, 23, [(2, 3, cert_2), (3, 1, cert_3), (5, 2, cert_5), (7, 1, cert_7), (19, 1, cert_19)]⟩
def cert_79811 : Cert := ⟨79811, 2, [(2, 1, cert_2), (5, 1, cert_5), (23, 1, cert_23), (347, 1, cert_347)]⟩
def cert_79813 : Cert := ⟨79813, 2, [(2, 2, cert_2), (3, 3, cert_3), (739, 1, cert_739)]⟩
def cert_79817 : Cert := ⟨79817, 3, [(2, 3, cert_2), (11, 1, cert_11), (907, 1, cert_907)]⟩
def cert_79823 : Cert := ⟨79823, 5, [(2, 1, cert_2), (107, 1, cert_107), (373, 1, cert_373)]⟩
def cert_79829 : Cert := ⟨79829, 2, [(2, 2, cert_2), (7, 1, cert_7), (2851, 1, cert_2851)]⟩
def cert_79841 : Cert := ⟨79841, 3, [(2, 5, cert_2), (5, 1, cert_5), (499, 1, cert_499)]⟩
def cert_79843 : Cert := ⟨79843, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1901, 1, cert_1901)]⟩
def cert_79861 : Cert := ⟨79861, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 3, cert_11)]⟩
def cert_79867 : Cert := ⟨79867, 2, [(2, 1, cert_2), (3, 4, cert_3), (17, 1, cert_17), (29, 1, cert_29)]⟩
def cert_79873 : Cert := ⟨79873, 7, [(2, 11, cert_2), (3, 1, cert_3), (13, 1, cert_13)]⟩
def cert_79889 : Cert := ⟨79889, 3, [(2, 4, cert_2), (4993, 1, cert_4993)]⟩
def cert_79901 : Cert := ⟨79901, 2, [(2, 2, cert_2), (5, 2, cert_5), (17, 1, cert_17), (47, 1, cert_47)]⟩
def cert_79903 : Cert := ⟨79903, 3, [(2, 1, cert_2), (3, 2, cert_3), (23, 1, cert_23), (193, 1, cert_193)]⟩
def cert_79907 : Cert := ⟨79907, 2, [(2, 1, cert_2), (39953, 1, cert_39953)]⟩
def cert_79939 : Cert := ⟨79939, 3, [(2, 1, cert_2), (3, 2, cert_3), (4441, 1, cert_4441)]⟩
def cert_79943 : Cert := ⟨79943, 5, [(2, 1, cert_2), (39971, 1, cert_39971)]⟩
def cert_79967 : Cert := ⟨79967, 5, [(2, 1, cert_2), (39983, 1, cert_39983)]⟩
def cert_79973 : Cert := ⟨79973, 2, [(2, 2, cert_2), (19993, 1, cert_19993)]⟩
def cert_79979 : Cert := ⟨79979, 2, [(2, 1, cert_2), (39989, 1, cert_39989)]⟩
def cert_79997 : Cert := ⟨79997, 2, [(2, 2, cert_2), (7, 1, cert_7), (2857, 1, cert_2857)]⟩
def cert_79999 : Cert := ⟨79999, 3, [(2, 1, cert_2), (3, 1, cert_3), (67, 1, cert_67), (199, 1, cert_199)]⟩
def cert_80039 : Cert := ⟨80039, 11, [(2, 1, cert_2), (7, 1, cert_7), (5717, 1, cert_5717)]⟩
def cert_80051 : Cert := ⟨80051, 2, [(2, 1, cert_2), (5, 2, cert_5), (1601, 1, cert_1601)]⟩
def cert_80071 : Cert := ⟨80071, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (157, 1, cert_157)]⟩
def cert_80077 : Cert := ⟨80077, 2, [(2, 2, cert_2), (3, 1, cert_3), (6673, 1, cert_6673)]⟩
def cert_80107 : Cert := ⟨80107, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 2, cert_13), (79, 1, cert_79)]⟩
def cert_80111 : Cert := ⟨80111, 11, [(2, 1, cert_2), (5, 1, cert_5), (8011, 1, cert_8011)]⟩
def cert_80149 : Cert := ⟨80149, 6, [(2, 2, cert_2), (3, 1, cert_3), (6679, 1, cert_6679)]⟩
def cert_80167 : Cert := ⟨80167, 3, [(2, 1, cert_2), (3, 1, cert_3), (31, 1, cert_31), (431, 1, cert_431)]⟩
def cert_80173 : Cert := ⟨80173, 6, [(2, 2, cert_2), (3, 2, cert_3), (17, 1, cert_17), (131, 1, cert_131)]⟩
def cert_80191 : Cert := ⟨80191, 11, [(2, 1, cert_2), (3, 6, cert_3), (5, 1, cert_5), (11, 1, cert_11)]⟩
def cert_80207 : Cert := ⟨80207, 5, [(2, 1, cert_2), (7, 1, cert_7), (17, 1, cert_17), (337, 1, cert_337)]⟩
def cert_80221 : Cert := ⟨80221, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (191, 1, cert_191)]⟩
def cert_80231 : Cert := ⟨80231, 7, [(2, 1, cert_2), (5, 1, cert_5), (71, 1, cert_71), (113, 1, cert_113)]⟩
def cert_80239 : Cert := ⟨80239, 3, [(2, 1, cert_2), (3, 1, cert_3), (43, 1, cert_43), (311, 1, cert_311)]⟩
def cert_80263 : Cert := ⟨80263, 3, [(2, 1, cert_2), (3, 2, cert_3), (7, 3, cert_7), (13, 1, cert_13)]⟩
def cert_80273 : Cert := ⟨80273, 3, [(2, 4, cert_2), (29, 1, cert_29), (173, 1, cert_173)]⟩
def cert_80279 : Cert := ⟨80279, 11, [(2, 1, cert_2), (11, 1, cert_11), (41, 1, cert_41), (89, 1, cert_89)]⟩
def cert_80287 : Cert := ⟨80287, 3, [(2, 1, cert_2), (3, 1, cert_3), (13381, 1, cert_13381)]⟩
def cert_80309 : Cert := ⟨80309, 2, [(2, 2, cert_2), (17, 1, cert_17), (1181, 1, cert_1181)]⟩
def cert_80317 : Cert := ⟨80317, 2, [(2, 2, cert_2), (3, 2, cert_3), (23, 1, cert_23), (97, 1, cert_97)]⟩
def cert_80329 : Cert := ⟨80329, 11, [(2, 3, cert_2), (3, 1, cert_3), (3347, 1, cert_3347)]⟩
def cert_80341 : Cert := ⟨80341, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (13, 1, cert_13), (103, 1, cert_103)]⟩
def cert_80347 : Cert := ⟨80347, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1913, 1, cert_1913)]⟩
def cert_80363 : Cert := ⟨80363, 2, [(2, 1, cert_2), (23, 1, cert_23), (1747, 1, cert_1747)]⟩
def cert_80369 : Cert := ⟨80369, 3, [(2, 4, cert_2), (5023, 1, cert_5023)]⟩
def cert_80387 : Cert := ⟨80387, 2, [(2, 1, cert_2), (40193, 1, cert_40193)]⟩
def cert_80407 : Cert := ⟨80407, 3, [(2, 1, cert_2), (3, 3, cert_3), (1489, 1, cert_1489)]⟩
def cert_80429 : Cert := ⟨80429, 2, [(2, 2, cert_2), (20107, 1, cert_20107)]⟩
def cert_80447 : Cert := ⟨80447, 5, [(2, 1, cert_2), (19, 1, cert_19), (29, 1, cert_29), (73, 1, cert_73)]⟩
def cert_80471 : Cert := ⟨80471, 17, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (619, 1, cert_619)]⟩
def cert_80473 : Cert := ⟨80473, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (479, 1, cert_479)]⟩
def cert_80489 : Cert := ⟨80489, 3, [(2, 3, cert_2), (10061, 1, cert_10061)]⟩
def cert_80491 : Cert := ⟨80491, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2683, 1, cert_2683)]⟩
def cert_80513 : Cert := ⟨80513, 3, [(2, 7, cert_2), (17, 1, cert_17), (37, 1, cert_37)]⟩
def cert_80527 : Cert := ⟨80527, 3, [(2, 1, cert_2), (3, 1, cert_3), (13421, 1, cert_13421)]⟩
def cert_80537 : Cert := ⟨80537, 3, [(2, 3, cert_2), (10067, 1, cert_10067)]⟩
def cert_80557 : Cert := ⟨80557, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 2, cert_7), (137, 1, cert_137)]⟩
def cert_80567 : Cert := ⟨80567, 5, [(2, 1, cert_2), (40283, 1, cert_40283)]⟩
def cert_80599 : Cert := ⟨80599, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (19, 1, cert_19), (101, 1, cert_101)]⟩
def cert_80603 : Cert := ⟨80603, 2, [(2, 1, cert_2), (191, 1, cert_191), (211, 1, cert_211)]⟩
def cert_80611 : Cert := ⟨80611, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2687, 1, cert_2687)]⟩
def cert_80621 : Cert := ⟨80621, 2, [(2, 2, cert_2), (5, 1, cert_5), (29, 1, cert_29), (139, 1, cert_139)]⟩
def cert_80627 : Cert := ⟨80627, 2, [(2, 1, cert_2), (7, 1, cert_7), (13, 1, cert_13), (443, 1, cert_443)]⟩
def cert_80629 : Cert := ⟨80629, 2, [(2, 2, cert_2), (3, 1, cert_3), (6719, 1, cert_6719)]⟩
def cert_80651 : Cert := ⟨80651, 2, [(2, 1, cert_2), (5, 2, cert_5), (1613, 1, cert_1613)]⟩
def cert_80657 : Cert := ⟨80657, 3, [(2, 4, cert_2), (71, 2, cert_71)]⟩
def cert_80669 : Cert := ⟨80669, 2, [(2, 2, cert_2), (7, 1, cert_7), (43, 1, cert_43), (67, 1, cert_67)]⟩
def cert_80671 : Cert := ⟨80671, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2689, 1, cert_2689)]⟩
def cert_80677 : Cert := ⟨80677, 2, [(2, 2, cert_2), (3, 5, cert_3), (83, 1, cert_83)]⟩
def cert_80681 : Cert := ⟨80681, 3, [(2, 3, cert_2), (5, 1, cert_5), (2017, 1, cert_2017)]⟩
def cert_80683 : Cert := ⟨80683, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (17, 1, cert_17), (113, 1, cert_113)]⟩
def cert_80687 : Cert := ⟨80687, 5, [(2, 1, cert_2), (40343, 1, cert_40343)]⟩
def cert_80701 : Cert := ⟨80701, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (269, 1, cert_269)]⟩
def cert_80713 : Cert := ⟨80713, 5, [(2, 3, cert_2), (3, 2, cert_3), (19, 1, cert_19), (59, 1, cert_59)]⟩
def cert_80737 : Cert := ⟨80737, 7, [(2, 5, cert_2), (3, 1, cert_3), (29, 2, cert_29)]⟩
def cert_80747 : Cert := ⟨80747, 2, [(2, 1, cert_2), (47, 1, cert_47), (859, 1, cert_859)]⟩
def cert_80749 : Cert := ⟨80749, 2, [(2, 2, cert_2), (3, 2, cert_3), (2243, 1, cert_2243)]⟩
def cert_80761 : Cert := ⟨80761, 11, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (673, 1, cert_673)]⟩
def cert_80777 : Cert := ⟨80777, 3, [(2, 3, cert_2), (23, 1, cert_23), (439, 1, cert_439)]⟩
def cert_80783 : Cert := ⟨80783, 5, [(2, 1, cert_2), (13, 2, cert_13), (239, 1, cert_239)]⟩
def cert_80809 : Cert := ⟨80809, 19, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13), (37, 1, cert_37)]⟩
def cert_80819 : Cert := ⟨80819, 2, [(2, 1, cert_2), (17, 1, cert_17), (2377, 1, cert_2377)]⟩
def cert_80831 : Cert := ⟨80831, 7, [(2, 1, cert_2), (5, 1, cert_5), (59, 1, cert_59), (137, 1, cert_137)]⟩
def cert_80833 : Cert := ⟨80833, 5, [(2, 6, cert_2), (3, 1, cert_3), (421, 1, cert_421)]⟩
def cert_80849 : Cert := ⟨80849, 3, [(2, 4, cert_2), (31, 1, cert_31), (163, 1, cert_163)]⟩
def cert_80897 : Cert := ⟨80897, 3, [(2, 10, cert_2), (79, 1, cert_79)]⟩
def cert_80909 : Cert := ⟨80909, 2, [(2, 2, cert_2), (113, 1, cert_113), (179, 1, cert_179)]⟩
def cert_80911 : Cert := ⟨80911, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (29, 1, cert_29), (31, 1, cert_31)]⟩
def cert_80917 : Cert := ⟨80917, 6, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (613, 1, cert_613)]⟩
def cert_80923 : Cert := ⟨80923, 2, [(2, 1, cert_2), (3, 1, cert_3), (13487, 1, cert_13487)]⟩
def cert_80929 : Cert := ⟨80929, 19, [(2, 5, cert_2), (3, 2, cert_3), (281, 1, cert_281)]⟩
def cert_80933 : Cert := ⟨80933, 2, [(2, 2, cert_2), (20233, 1, cert_20233)]⟩
def cert_80953 : Cert := ⟨80953, 7, [(2, 3, cert_2), (3, 1, cert_3), (3373, 1, cert_3373)]⟩
def cert_80989 : Cert := ⟨80989, 2, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (397, 1, cert_397)]⟩
def cert_81001 : Cert := ⟨81001, 11, [(2, 3, cert_2), (3, 4, cert_3), (5, 3, cert_5)]⟩
def cert_81013 : Cert := ⟨81013, 6, [(2, 2, cert_2), (3, 1, cert_3), (43, 1, cert_43), (157, 1, cert_157)]⟩
def cert_81017 : Cert := ⟨81017, 3, [(2, 3, cert_2), (13, 1, cert_13), (19, 1, cert_19), (41, 1, cert_41)]⟩
def cert_81019 : Cert := ⟨81019, 2, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (643, 1, cert_643)]⟩
def cert_81023 : Cert := ⟨81023, 5, [(2, 1, cert_2), (17, 1, cert_17), (2383, 1, cert_2383)]⟩
def cert_81031 : Cert := ⟨81031, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (37, 1, cert_37), (73, 1, cert_73)]⟩
def cert_81041 : Cert := ⟨81041, 6, [(2, 4, cert_2), (5, 1, cert_5), (1013, 1, cert_1013)]⟩
def cert_81043 : Cert := ⟨81043, 5, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (1039, 1, cert_1039)]⟩
def cert_81047 : Cert := ⟨81047, 5, [(2, 1, cert_2), (7, 2, cert_7), (827, 1, cert_827)]⟩
def cert_81049 : Cert := ⟨81049, 7, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (307, 1, cert_307)]⟩
def cert_81071 : Cert := ⟨81071, 7, [(2, 1, cert_2), (5, 1, cert_5), (11, 2, cert_11), (67, 1, cert_67)]⟩
def cert_81083 : Cert := ⟨81083, 2, [(2, 1, cert_2), (71, 1, cert_71), (571, 1, cert_571)]⟩
def cert_81097 : Cert := ⟨81097, 5, [(2, 3, cert_2), (3, 1, cert_3), (31, 1, cert_31), (109, 1, cert_109)]⟩
def cert_81101 : Cert := ⟨81101, 2, [(2, 2, cert_2), (5, 2, cert_5), (811, 1, cert_811)]⟩
def cert_81119 : Cert := ⟨81119, 11, [(2, 1, cert_2), (40559, 1, cert_40559)]⟩
def cert_81131 : Cert := ⟨81131, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (19, 1, cert_19), (61, 1, cert_61)]⟩
def cert_81157 : Cert := ⟨81157, 6, [(2, 2, cert_2), (3, 1, cert_3), (6763, 1, cert_6763)]⟩
def cert_81163 : Cert := ⟨81163, 2, [(2, 1, cert_2), (3, 5, cert_3), (167, 1, cert_167)]⟩
def cert_81173 : Cert := ⟨81173, 2, [(2, 2, cert_2), (7, 1, cert_7), (13, 1, cert_13), (223, 1, cert_223)]⟩
def cert_81181 : Cert := ⟨81181, 6, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (11, 1, cert_11), (41, 1, cert_41)]⟩
def cert_81197 : Cert := ⟨81197, 2, [(2, 2, cert_2), (53, 1, cert_53), (383, 1, cert_383)]⟩
def cert_81199 : Cert := ⟨81199, 6, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (347, 1, cert_347)]⟩
def cert_81203 : Cert := ⟨81203, 2, [(2, 1, cert_2), (11, 1, cert_11), (3691, 1, cert_3691)]⟩
def cert_81223 : Cert := ⟨81223, 5, [(2, 1, cert_2), (3, 1, cert_3), (13537, 1, cert_13537)]⟩
def cert_81233 : Cert := ⟨81233, 3, [(2, 4, cert_2), (5077, 1, cert_5077)]⟩
def cert_81281 : Cert := ⟨81281, 3, [(2, 7, cert_2), (5, 1, cert_5), (127, 1, cert_127)]⟩
def cert_81283 : Cert := ⟨81283, 2, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (23, 1, cert_23), (31, 1, cert_31)]⟩
def cert_81293 : Cert := ⟨81293, 2, [(2, 2, cert_2), (20323, 1, cert_20323)]⟩
def cert_81299 : Cert := ⟨81299, 2, [(2, 1, cert_2), (7, 1, cert_7), (5807, 1, cert_5807)]⟩
def cert_81307 : Cert := ⟨81307, 2, [(2, 1, cert_2), (3, 2, cert_3), (4517, 1, cert_4517)]⟩
def cert_81343 : Cert := ⟨81343, 6, [(2, 1, cert_2), (3, 2, cert_3), (4519, 1, cert_4519)]⟩
def cert_81353 : Cert := ⟨81353, 3, [(2, 3, cert_2), (10169, 1, cert_10169)]⟩
def cert_81359 : Cert := ⟨81359, 11, [(2, 1, cert_2), (19, 1, cert_19), (2141, 1, cert_2141)]⟩
def cert_81371 : Cert := ⟨81371, 2, [(2, 1, cert_2), (5, 1, cert_5), (79, 1, cert_79), (103, 1, cert_103)]⟩
def cert_81373 : Cert := ⟨81373, 2, [(2, 2, cert_2), (3, 1, cert_3), (6781, 1, cert_6781)]⟩
def cert_81401 : Cert := ⟨81401, 3, [(2, 3, cert_2), (5, 2, cert_5), (11, 1, cert_11), (37, 1, cert_37)]⟩
def cert_81409 : Cert := ⟨81409, 7, [(2, 9, cert_2), (3, 1, cert_3), (53, 1, cert_53)]⟩
def cert_81421 : Cert := ⟨81421, 11, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (59, 1, cert_59)]⟩
def cert_81439 : Cert := ⟨81439, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (277, 1, cert_277)]⟩
def cert_81457 : Cert := ⟨81457, 5, [(2, 4, cert_2), (3, 1, cert_3), (1697, 1, cert_1697)]⟩
def cert_81463 : Cert := ⟨81463, 5, [(2, 1, cert_2), (3, 1, cert_3), (13577, 1, cert_13577)]⟩
def cert_81509 : Cert := ⟨81509, 2, [(2, 2, cert_2), (7, 1, cert_7), (41, 1, cert_41), (71, 1, cert_71)]⟩
def cert_81517 : Cert := ⟨81517, 2, [(2, 2, cert_2), (3, 1, cert_3), (6793, 1, cert_6793)]⟩
def cert_81527 : Cert := ⟨81527, 5, [(2, 1, cert_2), (40763, 1, cert_40763)]⟩
def cert_81533 : Cert := ⟨81533, 3, [(2, 2, cert_2), (11, 1, cert_11), (17, 1, cert_17), (109, 1, cert_109)]⟩
def cert_81547 : Cert := ⟨81547, 3, [(2, 1, cert_2), (3, 1, cert_3), (13591, 1, cert_13591)]⟩
def cert_81551 : Cert := ⟨81551, 7, [(2, 1, cert_2), (5, 2, cert_5), (7, 1, cert_7), (233, 1, cert_233)]⟩
def cert_81553 : Cert := ⟨81553, 5, [(2, 4, cert_2), (3, 1, cert_3), (1699, 1, cert_1699)]⟩
def cert_81559 : Cert := ⟨81559, 6, [(2, 1, cert_2), (3, 2, cert_3), (23, 1, cert_23), (197, 1, cert_197)]⟩
def cert_81563 : Cert := ⟨81563, 2, [(2, 1, cert_2), (13, 1, cert_13), (3137, 1, cert_3137)]⟩
def cert_81611 : Cert := ⟨81611, 2, [(2, 1, cert_2), (5, 1, cert_5), (8161, 1, cert_8161)]⟩
def cert_81619 : Cert := ⟨81619, 3, [(2, 1, cert_2), (3, 1, cert_3), (61, 1, cert_61), (223, 1, cert_223)]⟩
def cert_81629 : Cert := ⟨81629, 2, [(2, 2, cert_2), (20407, 1, cert_20407)]⟩
def cert_81637 : Cert := ⟨81637, 2, [(2, 2, cert_2), (3, 1, cert_3), (6803, 1, cert_6803)]⟩
def cert_81649 : Cert := ⟨81649, 11, [(2, 4, cert_2), (3, 6, cert_3), (7, 1, cert_7)]⟩
def cert_81667 : Cert := ⟨81667, 3, [(2, 1, cert_2), (3, 2, cert_3), (13, 1, cert_13), (349, 1, cert_349)]⟩
def cert_81689 : Cert := ⟨81689, 3, [(2, 3, cert_2), (10211, 1, cert_10211)]⟩
def cert_81703 : Cert := ⟨81703, 3, [(2, 1, cert_2), (3, 3, cert_3), (17, 1, cert_17), (89, 1, cert_89)]⟩
def cert_81707 : Cert := ⟨81707, 2, [(2, 1, cert_2), (40853, 1, cert_40853)]⟩
def cert_81727 : Cert := ⟨81727, 3, [(2, 1, cert_2), (3, 1, cert_3), (53, 1, cert_53), (257, 1, cert_257)]⟩
def cert_81749 : Cert := ⟨81749, 2, [(2, 2, cert_2), (107, 1, cert_107), (191, 1, cert_191)]⟩
def cert_81761 : Cert := ⟨81761, 12, [(2, 5, cert_2), (5, 1, cert_5), (7, 1, cert_7), (73, 1, cert_73)]⟩
def cert_81799 : Cert := ⟨81799, 3, [(2, 1, cert_2), (3, 1, cert_3), (13633, 1, cert_13633)]⟩
def cert_81817 : Cert := ⟨81817, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (487, 1, cert_487)]⟩
def cert_81839 : Cert := ⟨81839, 7, [(2, 1, cert_2), (17, 1, cert_17), (29, 1, cert_29), (83, 1, cert_83)]⟩
def cert_81847 : Cert := ⟨81847, 3, [(2, 1, cert_2), (3, 2, cert_3), (4547, 1, cert_4547)]⟩
def cert_81899 : Cert := ⟨81899, 2, [(2, 1, cert_2), (40949, 1, cert_40949)]⟩
def cert_81901 : Cert := ⟨81901, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 2, cert_5), (7, 1, cert_7), (13, 1, cert_13)]⟩
def cert_81929 : Cert := ⟨81929, 3, [(2, 3, cert_2), (7, 2, cert_7), (11, 1, cert_11), (19, 1, cert_19)]⟩
def cert_81931 : Cert := ⟨81931, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2731, 1, cert_2731)]⟩
def cert_81937 : Cert := ⟨81937, 5, [(2, 4, cert_2), (3, 2, cert_3), (569, 1, cert_569)]⟩
def cert_81943 : Cert := ⟨81943, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1951, 1, cert_1951)]⟩
def cert_81953 : Cert := ⟨81953, 3, [(2, 5, cert_2), (13, 1, cert_13), (197, 1, cert_197)]⟩
def cert_81967 : Cert := ⟨81967, 5, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (719, 1, cert_719)]⟩
def cert_81971 : Cert := ⟨81971, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1171, 1, cert_1171)]⟩
def cert_81973 : Cert := ⟨81973, 2, [(2, 2, cert_2), (3, 4, cert_3), (11, 1, cert_11), (23, 1, cert_23)]⟩
def cert_82003 : Cert := ⟨82003, 2, [(2, 1, cert_2), (3, 1, cert_3), (79, 1, cert_79), (173, 1, cert_173)]⟩
def cert_82007 : Cert := ⟨82007, 5, [(2, 1, cert_2), (131, 1, cert_131), (313, 1, cert_313)]⟩
def cert_82009 : Cert := ⟨82009, 13, [(2, 3, cert_2), (3, 2, cert_3), (17, 1, cert_17), (67, 1, cert_67)]⟩
def cert_82013 : Cert := ⟨82013, 11, [(2, 2, cert_2), (7, 1, cert_7), (29, 1, cert_29), (101, 1, cert_101)]⟩
def cert_82037 : Cert := ⟨82037, 2, [(2, 2, cert_2), (20509, 1, cert_20509)]⟩
def cert_82067 : Cert := ⟨82067, 2, [(2, 1, cert_2), (37, 1, cert_37), (1109, 1, cert_1109)]⟩
def cert_82073 : Cert := ⟨82073, 3, [(2, 3, cert_2), (10259, 1, cert_10259)]⟩
def cert_82129 : Cert := ⟨82129, 13, [(2, 4, cert_2), (3, 1, cert_3), (29, 1, cert_29), (59, 1, cert_59)]⟩
def cert_82139 : Cert := ⟨82139, 6, [(2, 1, cert_2), (7, 1, cert_7), (5867, 1, cert_5867)]⟩
def cert_82141 : Cert := ⟨82141, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (37, 2, cert_37)]⟩
def cert_82163 : Cert := ⟨82163, 2, [(2, 1, cert_2), (41081, 1, cert_41081)]⟩
def cert_82171 : Cert := ⟨82171, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (11, 1, cert_11), (83, 1, cert_83)]⟩
def cert_82183 : Cert := ⟨82183, 21, [(2, 1, cert_2), (3, 1, cert_3), (13697, 1, cert_13697)]⟩
def cert_82189 : Cert := ⟨82189, 10, [(2, 2, cert_2), (3, 3, cert_3), (761, 1, cert_761)]⟩
def cert_82193 : Cert := ⟨82193, 5, [(2, 4, cert_2), (11, 1, cert_11), (467, 1, cert_467)]⟩
def cert_82207 : Cert := ⟨82207, 3, [(2, 1, cert_2), (3, 2, cert_3), (4567, 1, cert_4567)]⟩
def cert_82217 : Cert := ⟨82217, 3, [(2, 3, cert_2), (43, 1, cert_43), (239, 1, cert_239)]⟩
def cert_82219 : Cert := ⟨82219, 2, [(2, 1, cert_2), (3, 1, cert_3), (71, 1, cert_71), (193, 1, cert_193)]⟩
def cert_82223 : Cert := ⟨82223, 5, [(2, 1, cert_2), (7, 2, cert_7), (839, 1, cert_839)]⟩
def cert_82231 : Cert := ⟨82231, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2741, 1, cert_2741)]⟩
def cert_82241 : Cert := ⟨82241, 3, [(2, 6, cert_2), (5, 1, cert_5), (257, 1, cert_257)]⟩
def cert_82261 : Cert := ⟨82261, 6, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (457, 1, cert_457)]⟩
def cert_82267 : Cert := ⟨82267, 2, [(2, 1, cert_2), (3, 1, cert_3), (13711, 1, cert_13711)]⟩
def cert_82279 : Cert := ⟨82279, 6, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (653, 1, cert_653)]⟩
def cert_82339 : Cert := ⟨82339, 2, [(2, 1, cert_2), (3, 1, cert_3), (13723, 1, cert_13723)]⟩
def cert_82349 : Cert := ⟨82349, 3, [(2, 2, cert_2), (7, 1, cert_7), (17, 1, cert_17), (173, 1, cert_173)]⟩
def cert_82351 : Cert := ⟨82351, 3, [(2, 1, cert_2), (3, 3, cert_3), (5, 2, cert_5), (61, 1, cert_61)]⟩
def cert_82373 : Cert := ⟨82373, 2, [(2, 2, cert_2), (20593, 1, cert_20593)]⟩
def cert_82421 : Cert := ⟨82421, 2, [(2, 2, cert_2), (5, 1, cert_5), (13, 1, cert_13), (317, 1, cert_317)]⟩
def cert_82457 : Cert := ⟨82457, 3, [(2, 3, cert_2), (11, 1, cert_11), (937, 1, cert_937)]⟩
def cert_82463 : Cert := ⟨82463, 5, [(2, 1, cert_2), (41231, 1, cert_41231)]⟩
def cert_82469 : Cert := ⟨82469, 2, [(2, 2, cert_2), (53, 1, cert_53), (389, 1, cert_389)]⟩
def cert_82471 : Cert := ⟨82471, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2749, 1, cert_2749)]⟩
def cert_82483 : Cert := ⟨82483, 2, [(2, 1, cert_2), (3, 1, cert_3), (59, 1, cert_59), (233, 1, cert_233)]⟩
def cert_82487 : Cert := ⟨82487, 5, [(2, 1, cert_2), (41243, 1, cert_41243)]⟩
def cert_82493 : Cert := ⟨82493, 2, [(2, 2, cert_2), (41, 1, cert_41), (503, 1, cert_503)]⟩
def cert_82499 : Cert := ⟨82499, 6, [(2, 1, cert_2), (13, 1, cert_13), (19, 1, cert_19), (167, 1, cert_167)]⟩
def cert_82507 : Cert := ⟨82507, 2, [(2, 1, cert_2), (3, 1, cert_3), (13751, 1, cert_13751)]⟩
def cert_82529 : Cert := ⟨82529, 3, [(2, 5, cert_2), (2579, 1, cert_2579)]⟩
def cert_82531 : Cert := ⟨82531, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (131, 1, cert_131)]⟩
def cert_82549 : Cert := ⟨82549, 2, [(2, 2, cert_2), (3, 2, cert_3), (2293, 1, cert_2293)]⟩
def cert_82561 : Cert := ⟨82561, 7, [(2, 7, cert_2), (3, 1, cert_3), (5, 1, cert_5), (43, 1, cert_43)]⟩
def cert_82567 : Cert := ⟨82567, 3, [(2, 1, cert_2), (3, 3, cert_3), (11, 1, cert_11), (139, 1, cert_139)]⟩
def cert_82571 : Cert := ⟨82571, 6, [(2, 1, cert_2), (5, 1, cert_5), (23, 1, cert_23), (359, 1, cert_359)]⟩
def cert_82601 : Cert := ⟨82601, 3, [(2, 3, cert_2), (5, 2, cert_5), (7, 1, cert_7), (59, 1, cert_59)]⟩
def cert_82609 : Cert := ⟨82609, 11, [(2, 4, cert_2), (3, 1, cert_3), (1721, 1, cert_1721)]⟩
def cert_82619 : Cert := ⟨82619, 2, [(2, 1, cert_2), (101, 1, cert_101), (409, 1, cert_409)]⟩
def cert_82633 : Cert := ⟨82633, 5, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (313, 1, cert_313)]⟩
def cert_82651 : Cert := ⟨82651, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (19, 1, cert_19), (29, 1, cert_29)]⟩
def cert_82657 : Cert := ⟨82657, 10, [(2, 5, cert_2), (3, 2, cert_3), (7, 1, cert_7), (41, 1, cert_41)]⟩
def cert_82699 : Cert := ⟨82699, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (179, 1, cert_179)]⟩
def cert_82721 : Cert := ⟨82721, 6, [(2, 5, cert_2), (5, 1, cert_5), (11, 1, cert_11), (47, 1, cert_47)]⟩
def cert_82723 : Cert := ⟨82723, 2, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (811, 1, cert_811)]⟩
def cert_82729 : Cert := ⟨82729, 7, [(2, 3, cert_2), (3, 3, cert_3), (383, 1, cert_383)]⟩
def cert_82757 : Cert := ⟨82757, 2, [(2, 2, cert_2), (17, 1, cert_17), (1217, 1, cert_1217)]⟩
def cert_82759 : Cert := ⟨82759, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (1061, 1, cert_1061)]⟩
def cert_82763 : Cert := ⟨82763, 2, [(2, 1, cert_2), (41381, 1, cert_41381)]⟩
def cert_82781 : Cert := ⟨82781, 2, [(2, 2, cert_2), (5, 1, cert_5), (4139, 1, cert_4139)]⟩
def cert_82793 : Cert := ⟨82793, 3, [(2, 3, cert_2), (79, 1, cert_79), (131, 1, cert_131)]⟩
def cert_82799 : Cert := ⟨82799, 13, [(2, 1, cert_2), (41399, 1, cert_41399)]⟩
def cert_82813 : Cert := ⟨82813, 2, [(2, 2, cert_2), (3, 1, cert_3), (67, 1, cert_67), (103, 1, cert_103)]⟩
def cert_82837 : Cert := ⟨82837, 2, [(2, 2, cert_2), (3, 3, cert_3), (13, 1, cert_13), (59, 1, cert_59)]⟩
def cert_82883 : Cert := ⟨82883, 2, [(2, 1, cert_2), (29, 1, cert_29), (1429, 1, cert_1429)]⟩
def cert_82889 : Cert := ⟨82889, 3, [(2, 3, cert_2), (13, 1, cert_13), (797, 1, cert_797)]⟩
def cert_82903 : Cert := ⟨82903, 3, [(2, 1, cert_2), (3, 1, cert_3), (41, 1, cert_41), (337, 1, cert_337)]⟩
def cert_82913 : Cert := ⟨82913, 3, [(2, 5, cert_2), (2591, 1, cert_2591)]⟩
def cert_82963 : Cert := ⟨82963, 3, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (419, 1, cert_419)]⟩
def cert_82981 : Cert := ⟨82981, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (461, 1, cert_461)]⟩
def cert_82997 : Cert := ⟨82997, 2, [(2, 2, cert_2), (20749, 1, cert_20749)]⟩
def cert_83003 : Cert := ⟨83003, 2, [(2, 1, cert_2), (47, 1, cert_47), (883, 1, cert_883)]⟩
def cert_83009 : Cert := ⟨83009, 3, [(2, 6, cert_2), (1297, 1, cert_1297)]⟩
def cert_83047 : Cert := ⟨83047, 3, [(2, 1, cert_2), (3, 1, cert_3), (13841, 1, cert_13841)]⟩
def cert_83059 : Cert := ⟨83059, 2, [(2, 1, cert_2), (3, 1, cert_3), (109, 1, cert_109), (127, 1, cert_127)]⟩
def cert_83063 : Cert := ⟨83063, 5, [(2, 1, cert_2), (7, 1, cert_7), (17, 1, cert_17), (349, 1, cert_349)]⟩
def cert_83071 : Cert := ⟨83071, 14, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (13, 1, cert_13), (71, 1, cert_71)]⟩
def cert_83077 : Cert := ⟨83077, 14, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (23, 1, cert_23), (43, 1, cert_43)]⟩
def cert_83089 : Cert := ⟨83089, 7, [(2, 4, cert_2), (3, 2, cert_3), (577, 1, cert_577)]⟩
def cert_83101 : Cert := ⟨83101, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 2, cert_5), (277, 1, cert_277)]⟩
def cert_83117 : Cert := ⟨83117, 2, [(2, 2, cert_2), (11, 1, cert_11), (1889, 1, cert_1889)]⟩
def cert_83137 : Cert := ⟨83137, 5, [(2, 6, cert_2), (3, 1, cert_3), (433, 1, cert_433)]⟩
def cert_83177 : Cert := ⟨83177, 3, [(2, 3, cert_2), (37, 1, cert_37), (281, 1, cert_281)]⟩
def cert_83203 : Cert := ⟨83203, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (283, 1, cert_283)]⟩
def cert_83207 : Cert := ⟨83207, 5, [(2, 1, cert_2), (41603, 1, cert_41603)]⟩
def cert_83219 : Cert := ⟨83219, 2, [(2, 1, cert_2), (41609, 1, cert_41609)]⟩
def cert_83221 : Cert := ⟨83221, 7, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (19, 1, cert_19), (73, 1, cert_73)]⟩
def cert_83227 : Cert := ⟨83227, 5, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (13, 1, cert_13), (97, 1, cert_97)]⟩
def cert_83233 : Cert := ⟨83233, 7, [(2, 5, cert_2), (3, 2, cert_3), (17, 2, cert_17)]⟩
def cert_83243 : Cert := ⟨83243, 2, [(2, 1, cert_2), (41621, 1, cert_41621)]⟩
def cert_83257 : Cert := ⟨83257, 5, [(2, 3, cert_2), (3, 1, cert_3), (3469, 1, cert_3469)]⟩
def cert_83267 : Cert := ⟨83267, 2, [(2, 1, cert_2), (17, 1, cert_17), (31, 1, cert_31), (79, 1, cert_79)]⟩
def cert_83273 : Cert := ⟨83273, 3, [(2, 3, cert_2), (7, 1, cert_7), (1487, 1, cert_1487)]⟩
def cert_83299 : Cert := ⟨83299, 2, [(2, 1, cert_2), (3, 1, cert_3), (13883, 1, cert_13883)]⟩
def cert_83311 : Cert := ⟨83311, 12, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2777, 1, cert_2777)]⟩
def cert_83357 : Cert := ⟨83357, 2, [(2, 2, cert_2), (7, 1, cert_7), (13, 1, cert_13), (229, 1, cert_229)]⟩
def cert_83383 : Cert := ⟨83383, 3, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (1069, 1, cert_1069)]⟩
def cert_83389 : Cert := ⟨83389, 2, [(2, 2, cert_2), (3, 1, cert_3), (6949, 1, cert_6949)]⟩
def cert_83399 : Cert := ⟨83399, 7, [(2, 1, cert_2), (7, 2, cert_7), (23, 1, cert_23), (37, 1, cert_37)]⟩
def cert_83401 : Cert := ⟨83401, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 2, cert_5), (139, 1, cert_139)]⟩
def cert_83407 : Cert := ⟨83407, 5, [(2, 1, cert_2), (3, 1, cert_3), (13901, 1, cert_13901)]⟩
def cert_83417 : Cert := ⟨83417, 3, [(2, 3, cert_2), (10427, 1, cert_10427)]⟩
def cert_83431 : Cert := ⟨83431, 12, [(2, 1, cert_2), (3, 4, cert_3), (5, 1, cert_5), (103, 1, cert_103)]⟩
def cert_83437 : Cert := ⟨83437, 2, [(2, 2, cert_2), (3, 1, cert_3), (17, 1, cert_17), (409, 1, cert_409)]⟩
def cert_83449 : Cert := ⟨83449, 13, [(2, 3, cert_2), (3, 2, cert_3), (19, 1, cert_19), (61, 1, cert_61)]⟩
def cert_83459 : Cert := ⟨83459, 2, [(2, 1, cert_2), (41729, 1, cert_41729)]⟩
def cert_83471 : Cert := ⟨83471, 11, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (491, 1, cert_491)]⟩
def cert_83477 : Cert := ⟨83477, 2, [(2, 2, cert_2), (41, 1, cert_41), (509, 1, cert_509)]⟩
def cert_83497 : Cert := ⟨83497, 10, [(2, 3, cert_2), (3, 1, cert_3), (7, 2, cert_7), (71, 1, cert_71)]⟩
def cert_83561 : Cert := ⟨83561, 3, [(2, 3, cert_2), (5, 1, cert_5), (2089, 1, cert_2089)]⟩
def cert_83563 : Cert := ⟨83563, 2, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (733, 1, cert_733)]⟩
def cert_83579 : Cert := ⟨83579, 2, [(2, 1, cert_2), (11, 1, cert_11), (29, 1, cert_29), (131, 1, cert_131)]⟩
def cert_83591 : Cert := ⟨83591, 7, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (643, 1, cert_643)]⟩
def cert_83597 : Cert := ⟨83597, 2, [(2, 2, cert_2), (20899, 1, cert_20899)]⟩
def cert_83609 : Cert := ⟨83609, 3, [(2, 3, cert_2), (7, 1, cert_7), (1493, 1, cert_1493)]⟩
def cert_83617 : Cert := ⟨83617, 5, [(2, 5, cert_2), (3, 1, cert_3), (13, 1, cert_13), (67, 1, cert_67)]⟩
def cert_83621 : Cert := ⟨83621, 2, [(2, 2, cert_2), (5, 1, cert_5), (37, 1, cert_37), (113, 1, cert_113)]⟩
def cert_83639 : Cert := ⟨83639, 19, [(2, 1, cert_2), (19, 1, cert_19), (31, 1, cert_31), (71, 1, cert_71)]⟩
def cert_83641 : Cert := ⟨83641, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (41, 1, cert_41)]⟩
def cert_83653 : Cert := ⟨83653, 5, [(2, 2, cert_2), (3, 1, cert_3), (6971, 1, cert_6971)]⟩
def cert_83663 : Cert := ⟨83663, 5, [(2, 1, cert_2), (59, 1, cert_59), (709, 1, cert_709)]⟩
def cert_83689 : Cert := ⟨83689, 13, [(2, 3, cert_2), (3, 1, cert_3), (11, 1, cert_11), (317, 1, cert_317)]⟩
def cert_83701 : Cert := ⟨83701, 6, [(2, 2, cert_2), (3, 3, cert_3), (5, 2, cert_5), (31, 1, cert_31)]⟩
def cert_83717 : Cert := ⟨83717, 2, [(2, 2, cert_2), (20929, 1, cert_20929)]⟩
def cert_83719 : Cert := ⟨83719, 6, [(2, 1, cert_2), (3, 2, cert_3), (4651, 1, cert_4651)]⟩
def cert_83761 : Cert := ⟨83761, 11, [(2, 4, cert_2), (3, 1, cert_3), (5, 1, cert_5), (349, 1, cert_349)]⟩
def cert_83773 : Cert := ⟨83773, 5, [(2, 2, cert_2), (3, 2, cert_3), (13, 1, cert_13), (179, 1, cert_179)]⟩
def cert_83777 : Cert := ⟨83777, 3, [(2, 6, cert_2), (7, 1, cert_7), (11, 1, cert_11), (17, 1, cert_17)]⟩
def cert_83813 : Cert := ⟨83813, 2, [(2, 2, cert_2), (23, 1, cert_23), (911, 1, cert_911)]⟩
def cert_83833 : Cert := ⟨83833, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (499, 1, cert_499)]⟩
def cert_83843 : Cert := ⟨83843, 2, [(2, 1, cert_2), (11, 1, cert_11), (37, 1, cert_37), (103, 1, cert_103)]⟩
def cert_83857 : Cert := ⟨83857, 5, [(2, 4, cert_2), (3, 1, cert_3), (1747, 1, cert_1747)]⟩
def cert_83869 : Cert := ⟨83869, 6, [(2, 2, cert_2), (3, 1, cert_3), (29, 1, cert_29), (241, 1, cert_241)]⟩
def cert_83873 : Cert := ⟨83873, 3, [(2, 5, cert_2), (2621, 1, cert_2621)]⟩
def cert_83891 : Cert := ⟨83891, 2, [(2, 1, cert_2), (5, 1, cert_5), (8389, 1, cert_8389)]⟩
def cert_83911 : Cert := ⟨83911, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2797, 1, cert_2797)]⟩
def cert_83921 : Cert := ⟨83921, 3, [(2, 4, cert_2), (5, 1, cert_5), (1049, 1, cert_1049)]⟩
def cert_83933 : Cert := ⟨83933, 2, [(2, 2, cert_2), (20983, 1, cert_20983)]⟩
def cert_83939 : Cert := ⟨83939, 2, [(2, 1, cert_2), (41969, 1, cert_41969)]⟩
def cert_83969 : Cert := ⟨83969, 3, [(2, 11, cert_2), (41, 1, cert_41)]⟩
def cert_83983 : Cert := ⟨83983, 5, [(2, 1, cert_2), (3, 1, cert_3), (13997, 1, cert_13997)]⟩
def cert_83987 : Cert := ⟨83987, 2, [(2, 1, cert_2), (7, 2, cert_7), (857, 1, cert_857)]⟩
def cert_84011 : Cert := ⟨84011, 6, [(2, 1, cert_2), (5, 1, cert_5), (31, 1, cert_31), (271, 1, cert_271)]⟩
def cert_84017 : Cert := ⟨84017, 3, [(2, 4, cert_2), (59, 1, cert_59), (89, 1, cert_89)]⟩
def cert_84047 : Cert := ⟨84047, 5, [(2, 1, cert_2), (42023, 1, cert_42023)]⟩
def cert_84059 : Cert := ⟨84059, 2, [(2, 1, cert_2), (13, 1, cert_13), (53, 1, cert_53), (61, 1, cert_61)]⟩
def cert_84061 : Cert := ⟨84061, 7, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (467, 1, cert_467)]⟩
def cert_84089 : Cert := ⟨84089, 3, [(2, 3, cert_2), (23, 1, cert_23), (457, 1, cert_457)]⟩
def cert_84121 : Cert := ⟨84121, 13, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (701, 1, cert_701)]⟩
def cert_84131 : Cert := ⟨84131, 2, [(2, 1, cert_2), (5, 1, cert_5), (47, 1, cert_47), (179, 1, cert_179)]⟩
def cert_84137 : Cert := ⟨84137, 3, [(2, 3, cert_2), (13, 1, cert_13), (809, 1, cert_809)]⟩
def cert_84163 : Cert := ⟨84163, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 2, cert_13), (83, 1, cert_83)]⟩
def cert_84179 : Cert := ⟨84179, 2, [(2, 1, cert_2), (42089, 1, cert_42089)]⟩
def cert_84191 : Cert := ⟨84191, 7, [(2, 1, cert_2), (5, 1, cert_5), (8419, 1, cert_8419)]⟩
def cert_84211 : Cert := ⟨84211, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (401, 1, cert_401)]⟩
def cert_84221 : Cert := ⟨84221, 2, [(2, 2, cert_2), (5, 1, cert_5), (4211, 1, cert_4211)]⟩
def cert_84223 : Cert := ⟨84223, 6, [(2, 1, cert_2), (3, 2, cert_3), (4679, 1, cert_4679)]⟩
def cert_84229 : Cert := ⟨84229, 2, [(2, 2, cert_2), (3, 1, cert_3), (7019, 1, cert_7019)]⟩
def cert_84247 : Cert := ⟨84247, 5, [(2, 1, cert_2), (3, 1, cert_3), (19, 1, cert_19), (739, 1, cert_739)]⟩
def cert_84263 : Cert := ⟨84263, 5, [(2, 1, cert_2), (42131, 1, cert_42131)]⟩
def cert_84299 : Cert := ⟨84299, 2, [(2, 1, cert_2), (113, 1, cert_113), (373, 1, cert_373)]⟩
def cert_84313 : Cert := ⟨84313, 5, [(2, 3, cert_2), (3, 2, cert_3), (1171, 1, cert_1171)]⟩
def cert_84317 : Cert := ⟨84317, 2, [(2, 2, cert_2), (107, 1, cert_107), (197, 1, cert_197)]⟩
def cert_84319 : Cert := ⟨84319, 6, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (23, 1, cert_23), (47, 1, cert_47)]⟩
def cert_84347 : Cert := ⟨84347, 2, [(2, 1, cert_2), (181, 1, cert_181), (233, 1, cert_233)]⟩
def cert_84349 : Cert := ⟨84349, 2, [(2, 2, cert_2), (3, 3, cert_3), (11, 1, cert_11), (71, 1, cert_71)]⟩
def cert_84377 : Cert := ⟨84377, 3, [(2, 3, cert_2), (53, 1, cert_53), (199, 1, cert_199)]⟩
def cert_84389 : Cert := ⟨84389, 2, [(2, 2, cert_2), (17, 2, cert_17), (73, 1, cert_73)]⟩
def cert_84391 : Cert := ⟨84391, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (29, 1, cert_29), (97, 1, cert_97)]⟩
def cert_84401 : Cert := ⟨84401, 3, [(2, 4, cert_2), (5, 2, cert_5), (211, 1, cert_211)]⟩
def cert_84407 : Cert := ⟨84407, 5, [(2, 1, cert_2), (7, 1, cert_7), (6029, 1, cert_6029)]⟩
def cert_84421 : Cert := ⟨84421, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (67, 1, cert_67)]⟩
def cert_84431 : Cert := ⟨84431, 7, [(2, 1, cert_2), (5, 1, cert_5), (8443, 1, cert_8443)]⟩
def cert_84437 : Cert := ⟨84437, 2, [(2, 2, cert_2), (11, 1, cert_11), (19, 1, cert_19), (101, 1, cert_101)]⟩
def cert_84443 : Cert := ⟨84443, 2, [(2, 1, cert_2), (42221, 1, cert_42221)]⟩
def cert_84449 : Cert := ⟨84449, 3, [(2, 5, cert_2), (7, 1, cert_7), (13, 1, cert_13), (29, 1, cert_29)]⟩
def cert_84457 : Cert := ⟨84457, 5, [(2, 3, cert_2), (3, 3, cert_3), (17, 1, cert_17), (23, 1, cert_23)]⟩
def cert_84463 : Cert := ⟨84463, 5, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2011, 1, cert_2011)]⟩
def cert_84467 : Cert := ⟨84467, 2, [(2, 1, cert_2), (157, 1, cert_157), (269, 1, cert_269)]⟩
def cert_84481 : Cert := ⟨84481, 7, [(2, 9, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11)]⟩
def cert_84499 : Cert := ⟨84499, 2, [(2, 1, cert_2), (3, 1, cert_3), (14083, 1, cert_14083)]⟩
def cert_84503 : Cert := ⟨84503, 15, [(2, 1, cert_2), (11, 1, cert_11), (23, 1, cert_23), (167, 1, cert_167)]⟩
def cert_84509 : Cert := ⟨84509, 2, [(2, 2, cert_2), (37, 1, cert_37), (571, 1, cert_571)]⟩
def cert_84523 : Cert := ⟨84523, 2, [(2, 1, cert_2), (3, 1, cert_3), (14087, 1, cert_14087)]⟩
def cert_84533 : Cert := ⟨84533, 2, [(2, 2, cert_2), (7, 1, cert_7), (3019, 1, cert_3019)]⟩
def cert_84551 : Cert := ⟨84551, 19, [(2, 1, cert_2), (5, 2, cert_5), (19, 1, cert_19), (89, 1, cert_89)]⟩
def cert_84559 : Cert := ⟨84559, 3, [(2, 1, cert_2), (3, 1, cert_3), (17, 1, cert_17), (829, 1, cert_829)]⟩
def cert_84589 : Cert := ⟨84589, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (19, 1, cert_19), (53, 1, cert_53)]⟩
def cert_84629 : Cert := ⟨84629, 2, [(2, 2, cert_2), (21157, 1, cert_21157)]⟩
def cert_84649 : Cert := ⟨84649, 13, [(2, 3, cert_2), (3, 1, cert_3), (3527, 1, cert_3527)]⟩
def cert_84653 : Cert := ⟨84653, 2, [(2, 2, cert_2), (21163, 1, cert_21163)]⟩
def cert_84659 : Cert := ⟨84659, 2, [(2, 1, cert_2), (7, 1, cert_7), (6047, 1, cert_6047)]⟩
def cert_84673 : Cert := ⟨84673, 10, [(2, 6, cert_2), (3, 3, cert_3), (7, 2, cert_7)]⟩
def cert_84691 : Cert := ⟨84691, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (941, 1, cert_941)]⟩
def cert_84697 : Cert := ⟨84697, 11, [(2, 3, cert_2), (3, 1, cert_3), (3529, 1, cert_3529)]⟩
def cert_84701 : Cert := ⟨84701, 2, [(2, 2, cert_2), (5, 2, cert_5), (7, 1, cert_7), (11, 2, cert_11)]⟩
def cert_84719 : Cert := ⟨84719, 13, [(2, 1, cert_2), (42359, 1, cert_42359)]⟩
def cert_84731 : Cert := ⟨84731, 2, [(2, 1, cert_2), (5, 1, cert_5), (37, 1, cert_37), (229, 1, cert_229)]⟩
def cert_84737 : Cert := ⟨84737, 3, [(2, 8, cert_2), (331, 1, cert_331)]⟩
def cert_84751 : Cert := ⟨84751, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 3, cert_5), (113, 1, cert_113)]⟩
def cert_84761 : Cert := ⟨84761, 7, [(2, 3, cert_2), (5, 1, cert_5), (13, 1, cert_13), (163, 1, cert_163)]⟩
def cert_84787 : Cert := ⟨84787, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (1087, 1, cert_1087)]⟩
def cert_84793 : Cert := ⟨84793, 5, [(2, 3, cert_2), (3, 1, cert_3), (3533, 1, cert_3533)]⟩
def cert_84809 : Cert := ⟨84809, 3, [(2, 3, cert_2), (10601, 1, cert_10601)]⟩
def cert_84811 : Cert := ⟨84811, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (257, 1, cert_257)]⟩
def cert_84827 : Cert := ⟨84827, 2, [(2, 1, cert_2), (7, 1, cert_7), (73, 1, cert_73), (83, 1, cert_83)]⟩
def cert_84857 : Cert := ⟨84857, 3, [(2, 3, cert_2), (10607, 1, cert_10607)]⟩
def cert_84859 : Cert := ⟨84859, 2, [(2, 1, cert_2), (3, 1, cert_3), (14143, 1, cert_14143)]⟩
def cert_84869 : Cert := ⟨84869, 3, [(2, 2, cert_2), (7, 2, cert_7), (433, 1, cert_433)]⟩
def cert_84871 : Cert := ⟨84871, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (23, 1, cert_23), (41, 1, cert_41)]⟩
def cert_84913 : Cert := ⟨84913, 5, [(2, 4, cert_2), (3, 1, cert_3), (29, 1, cert_29), (61, 1, cert_61)]⟩
def cert_84961 : Cert := ⟨84961, 11, [(2, 5, cert_2), (3, 2, cert_3), (5, 1, cert_5), (59, 1, cert_59)]⟩
def cert_84967 : Cert := ⟨84967, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (17, 2, cert_17)]⟩
def cert_84977 : Cert := ⟨84977, 3, [(2, 4, cert_2), (47, 1, cert_47), (113, 1, cert_113)]⟩
def cert_84979 : Cert := ⟨84979, 2, [(2, 1, cert_2), (3, 2, cert_3), (4721, 1, cert_4721)]⟩
def cert_84991 : Cert := ⟨84991, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2833, 1, cert_2833)]⟩
def cert_85009 : Cert := ⟨85009, 13, [(2, 4, cert_2), (3, 1, cert_3), (7, 1, cert_7), (11, 1, cert_11), (23, 1, cert_23)]⟩
def cert_85027 : Cert := ⟨85027, 2, [(2, 1, cert_2), (3, 1, cert_3), (37, 1, cert_37), (383, 1, cert_383)]⟩
def cert_85037 : Cert := ⟨85037, 2, [(2, 2, cert_2), (7, 1, cert_7), (3037, 1, cert_3037)]⟩
def cert_85049 : Cert := ⟨85049, 3, [(2, 3, cert_2), (10631, 1, cert_10631)]⟩
def cert_85061 : Cert := ⟨85061, 2, [(2, 2, cert_2), (5, 1, cert_5), (4253, 1, cert_4253)]⟩
def cert_85081 : Cert := ⟨85081, 7, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (709, 1, cert_709)]⟩
def cert_85087 : Cert := ⟨85087, 3, [(2, 1, cert_2), (3, 2, cert_3), (29, 1, cert_29), (163, 1, cert_163)]⟩
def cert_85091 : Cert := ⟨85091, 6, [(2, 1, cert_2), (5, 1, cert_5), (67, 1, cert_67), (127, 1, cert_127)]⟩
def cert_85093 : Cert := ⟨85093, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1013, 1, cert_1013)]⟩
def cert_85103 : Cert := ⟨85103, 5, [(2, 1, cert_2), (17, 1, cert_17), (2503, 1, cert_2503)]⟩
def cert_85109 : Cert := ⟨85109, 2, [(2, 2, cert_2), (21277, 1, cert_21277)]⟩
def cert_85133 : Cert := ⟨85133, 2, [(2, 2, cert_2), (21283, 1, cert_21283)]⟩
def cert_85147 : Cert := ⟨85147, 2, [(2, 1, cert_2), (3, 1, cert_3), (23, 1, cert_23), (617, 1, cert_617)]⟩
def cert_85159 : Cert := ⟨85159, 3, [(2, 1, cert_2), (3, 3, cert_3), (19, 1, cert_19), (83, 1, cert_83)]⟩
def cert_85199 : Cert := ⟨85199, 7, [(2, 1, cert_2), (41, 1, cert_41), (1039, 1, cert_1039)]⟩
def cert_85201 : Cert := ⟨85201, 22, [(2, 4, cert_2), (3, 1, cert_3), (5, 2, cert_5), (71, 1, cert_71)]⟩
def cert_85213 : Cert := ⟨85213, 6, [(2, 2, cert_2), (3, 4, cert_3), (263, 1, cert_263)]⟩
def cert_85223 : Cert := ⟨85223, 5, [(2, 1, cert_2), (42611, 1, cert_42611)]⟩
def cert_85297 : Cert := ⟨85297, 15, [(2, 4, cert_2), (3, 1, cert_3), (1777, 1, cert_1777)]⟩
def cert_85303 : Cert := ⟨85303, 5, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (677, 1, cert_677)]⟩
def cert_85313 : Cert := ⟨85313, 3, [(2, 6, cert_2), (31, 1, cert_31), (43, 1, cert_43)]⟩
def cert_85331 : Cert := ⟨85331, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (23, 1, cert_23), (53, 1, cert_53)]⟩
def cert_85333 : Cert := ⟨85333, 5, [(2, 2, cert_2), (3, 1, cert_3), (13, 1, cert_13), (547, 1, cert_547)]⟩
def cert_85361 : Cert := ⟨85361, 3, [(2, 4, cert_2), (5, 1, cert_5), (11, 1, cert_11), (97, 1, cert_97)]⟩
def cert_85363 : Cert := ⟨85363, 3, [(2, 1, cert_2), (3, 1, cert_3), (41, 1, cert_41), (347, 1, cert_347)]⟩
def cert_85369 : Cert := ⟨85369, 17, [(2, 3, cert_2), (3, 1, cert_3), (3557, 1, cert_3557)]⟩
def cert_85381 : Cert := ⟨85381, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1423, 1, cert_1423)]⟩
def cert_85411 : Cert := ⟨85411, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (13, 1, cert_13), (73, 1, cert_73)]⟩
def cert_85427 : Cert := ⟨85427, 2, [(2, 1, cert_2), (11, 2, cert_11), (353, 1, cert_353)]⟩
def cert_85429 : Cert := ⟨85429, 6, [(2, 2, cert_2), (3, 3, cert_3), (7, 1, cert_7), (113, 1, cert_113)]⟩
def cert_85439 : Cert := ⟨85439, 7, [(2, 1, cert_2), (42719, 1, cert_42719)]⟩
def cert_85453 : Cert := ⟨85453, 2, [(2, 2, cert_2), (3, 1, cert_3), (7121, 1, cert_7121)]⟩
def cert_85487 : Cert := ⟨85487, 5, [(2, 1, cert_2), (42743, 1, cert_42743)]⟩
def cert_85513 : Cert := ⟨85513, 5, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (509, 1, cert_509)]⟩
def cert_85517 : Cert := ⟨85517, 2, [(2, 2, cert_2), (21379, 1, cert_21379)]⟩
def cert_85523 : Cert := ⟨85523, 2, [(2, 1, cert_2), (61, 1, cert_61), (701, 1, cert_701)]⟩
def cert_85531 : Cert := ⟨85531, 14, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2851, 1, cert_2851)]⟩
def cert_85549 : Cert := ⟨85549, 2, [(2, 2, cert_2), (3, 1, cert_3), (7129, 1, cert_7129)]⟩
def cert_85571 : Cert := ⟨85571, 2, [(2, 1, cert_2), (5, 1, cert_5), (43, 1, cert_43), (199, 1, cert_199)]⟩
def cert_85577 : Cert := ⟨85577, 3, [(2, 3, cert_2), (19, 1, cert_19), (563, 1, cert_563)]⟩
def cert_85597 : Cert := ⟨85597, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1019, 1, cert_1019)]⟩
def cert_85601 : Cert := ⟨85601, 3, [(2, 5, cert_2), (5, 2, cert_5), (107, 1, cert_107)]⟩
def cert_85607 : Cert := ⟨85607, 5, [(2, 1, cert_2), (23, 1, cert_23), (1861, 1, cert_1861)]⟩
def cert_85621 : Cert := ⟨85621, 10, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1427, 1, cert_1427)]⟩
def cert_85627 : Cert := ⟨85627, 2, [(2, 1, cert_2), (3, 2, cert_3), (67, 1, cert_67), (71, 1, cert_71)]⟩
def cert_85639 : Cert := ⟨85639, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2039, 1, cert_2039)]⟩
def cert_85667 : Cert := ⟨85667, 5, [(2, 1, cert_2), (7, 1, cert_7), (29, 1, cert_29), (211, 1, cert_211)]⟩
def cert_85669 : Cert := ⟨85669, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 2, cert_11), (59, 1, cert_59)]⟩
def cert_85691 : Cert := ⟨85691, 2, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (19, 1, cert_19), (41, 1, cert_41)]⟩
def cert_85703 : Cert := ⟨85703, 5, [(2, 1, cert_2), (73, 1, cert_73), (587, 1, cert_587)]⟩
def cert_85717 : Cert := ⟨85717, 2, [(2, 2, cert_2), (3, 2, cert_3), (2381, 1, cert_2381)]⟩
def cert_85733 : Cert := ⟨85733, 2, [(2, 2, cert_2), (21433, 1, cert_21433)]⟩
def cert_85751 : Cert := ⟨85751, 14, [(2, 1, cert_2), (5, 3, cert_5), (7, 3, cert_7)]⟩
def cert_85781 : Cert := ⟨85781, 2, [(2, 2, cert_2), (5, 1, cert_5), (4289, 1, cert_4289)]⟩
def cert_85793 : Cert := ⟨85793, 3, [(2, 5, cert_2), (7, 1, cert_7), (383, 1, cert_383)]⟩
def cert_85817 : Cert := ⟨85817, 3, [(2, 3, cert_2), (17, 1, cert_17), (631, 1, cert_631)]⟩
def cert_85819 : Cert := ⟨85819, 2, [(2, 1, cert_2), (3, 1, cert_3), (14303, 1, cert_14303)]⟩
def cert_85829 : Cert := ⟨85829, 2, [(2, 2, cert_2), (43, 1, cert_43), (499, 1, cert_499)]⟩
def cert_85831 : Cert := ⟨85831, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2861, 1, cert_2861)]⟩
def cert_85837 : Cert := ⟨85837, 2, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (311, 1, cert_311)]⟩
def cert_85843 : Cert := ⟨85843, 3, [(2, 1, cert_2), (3, 2, cert_3), (19, 1, cert_19), (251, 1, cert_251)]⟩
def cert_85847 : Cert := ⟨85847, 5, [(2, 1, cert_2), (42923, 1, cert_42923)]⟩
def cert_85853 : Cert := ⟨85853, 2, [(2, 2, cert_2), (13, 2, cert_13), (127, 1, cert_127)]⟩
def cert_85889 : Cert := ⟨85889, 3, [(2, 7, cert_2), (11, 1, cert_11), (61, 1, cert_61)]⟩
def cert_85903 : Cert := ⟨85903, 3, [(2, 1, cert_2), (3, 1, cert_3), (103, 1, cert_103), (139, 1, cert_139)]⟩
def cert_85909 : Cert := ⟨85909, 2, [(2, 2, cert_2), (3, 1, cert_3), (7159, 1, cert_7159)]⟩
def cert_85933 : Cert := ⟨85933, 5, [(2, 2, cert_2), (3, 2, cert_3), (7, 1, cert_7), (11, 1, cert_11), (31, 1, cert_31)]⟩
def cert_85991 : Cert := ⟨85991, 11, [(2, 1, cert_2), (5, 1, cert_5), (8599, 1, cert_8599)]⟩
def cert_85999 : Cert := ⟨85999, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (1303, 1, cert_1303)]⟩
def cert_86011 : Cert := ⟨86011, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (47, 1, cert_47), (61, 1, cert_61)]⟩
def cert_86027 : Cert := ⟨86027, 2, [(2, 1, cert_2), (43013, 1, cert_43013)]⟩
def cert_86029 : Cert := ⟨86029, 2, [(2, 2, cert_2), (3, 1, cert_3), (67, 1, cert_67), (107, 1, cert_107)]⟩
def cert_86069 : Cert := ⟨86069, 2, [(2, 2, cert_2), (21517, 1, cert_21517)]⟩
def cert_86083 : Cert := ⟨86083, 2, [(2, 1, cert_2), (3, 1, cert_3), (14347, 1, cert_14347)]⟩
def cert_86111 : Cert := ⟨86111, 11, [(2, 1, cert_2), (5, 1, cert_5), (79, 1, cert_79), (109, 1, cert_109)]⟩
def cert_86113 : Cert := ⟨86113, 5, [(2, 5, cert_2), (3, 2, cert_3), (13, 1, cert_13), (23, 1, cert_23)]⟩
def cert_86117 : Cert := ⟨86117, 2, [(2, 2, cert_2), (21529, 1, cert_21529)]⟩
def cert_86131 : Cert := ⟨86131, 2, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (11, 1, cert_11), (29, 1, cert_29)]⟩
def cert_86143 : Cert := ⟨86143, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 2, cert_7), (293, 1, cert_293)]⟩
def cert_86171 : Cert := ⟨86171, 7, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (1231, 1, cert_1231)]⟩
def cert_86179 : Cert := ⟨86179, 2, [(2, 1, cert_2), (3, 1, cert_3), (53, 1, cert_53), (271, 1, cert_271)]⟩
def cert_86183 : Cert := ⟨86183, 5, [(2, 1, cert_2), (41, 1, cert_41), (1051, 1, cert_1051)]⟩
def cert_86197 : Cert := ⟨86197, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (653, 1, cert_653)]⟩
def cert_86239 : Cert := ⟨86239, 3, [(2, 1, cert_2), (3, 3, cert_3), (1597, 1, cert_1597)]⟩
def cert_86243 : Cert := ⟨86243, 2, [(2, 1, cert_2), (13, 1, cert_13), (31, 1, cert_31), (107, 1, cert_107)]⟩
def cert_86249 : Cert := ⟨86249, 3, [(2, 3, cert_2), (10781, 1, cert_10781)]⟩
def cert_86257 : Cert := ⟨86257, 5, [(2, 4, cert_2), (3, 2, cert_3), (599, 1, cert_599)]⟩
def cert_86263 : Cert := ⟨86263, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (1307, 1, cert_1307)]⟩
def cert_86269 : Cert := ⟨86269, 6, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (13, 1, cert_13), (79, 1, cert_79)]⟩
def cert_86291 : Cert := ⟨86291, 2, [(2, 1, cert_2), (5, 1, cert_5), (8629, 1, cert_8629)]⟩
def cert_86293 : Cert := ⟨86293, 2, [(2, 2, cert_2), (3, 3, cert_3), (17, 1, cert_17), (47, 1, cert_47)]⟩
def cert_86297 : Cert := ⟨86297, 3, [(2, 3, cert_2), (7, 1, cert_7), (23, 1, cert_23), (67, 1, cert_67)]⟩
def cert_86311 : Cert := ⟨86311, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (7, 1, cert_7), (137, 1, cert_137)]⟩
def cert_86323 : Cert := ⟨86323, 2, [(2, 1, cert_2), (3, 1, cert_3), (14387, 1, cert_14387)]⟩
def cert_86341 : Cert := ⟨86341, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1439, 1, cert_1439)]⟩
def cert_86351 : Cert := ⟨86351, 13, [(2, 1, cert_2), (5, 2, cert_5), (11, 1, cert_11), (157, 1, cert_157)]⟩
def cert_86353 : Cert := ⟨86353, 10, [(2, 4, cert_2), (3, 1, cert_3), (7, 1, cert_7), (257, 1, cert_257)]⟩
def cert_86357 : Cert := ⟨86357, 2, [(2, 2, cert_2), (21589, 1, cert_21589)]⟩
def cert_86369 : Cert := ⟨86369, 3, [(2, 5, cert_2), (2699, 1, cert_2699)]⟩
def cert_86371 : Cert := ⟨86371, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2879, 1, cert_2879)]⟩
def cert_86381 : Cert := ⟨86381, 3, [(2, 2, cert_2), (5, 1, cert_5), (7, 1, cert_7), (617, 1, cert_617)]⟩
def cert_86389 : Cert := ⟨86389, 2, [(2, 2, cert_2), (3, 1, cert_3), (23, 1, cert_23), (313, 1, cert_313)]⟩
def cert_86399 : Cert := ⟨86399, 11, [(2, 1, cert_2), (13, 1, cert_13), (3323, 1, cert_3323)]⟩
def cert_86413 : Cert := ⟨86413, 2, [(2, 2, cert_2), (3, 1, cert_3), (19, 1, cert_19), (379, 1, cert_379)]⟩
def cert_86423 : Cert := ⟨86423, 5, [(2, 1, cert_2), (7, 1, cert_7), (6173, 1, cert_6173)]⟩
def cert_86441 : Cert := ⟨86441, 3, [(2, 3, cert_2), (5, 1, cert_5), (2161, 1, cert_2161)]⟩
def cert_86453 : Cert := ⟨86453, 2, [(2, 2, cert_2), (21613, 1, cert_21613)]⟩
def cert_86461 : Cert := ⟨86461, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (131, 1, cert_131)]⟩
def cert_86467 : Cert := ⟨86467, 2, [(2, 1, cert_2), (3, 1, cert_3), (14411, 1, cert_14411)]⟩
def cert_86477 : Cert := ⟨86477, 2, [(2, 2, cert_2), (13, 1, cert_13), (1663, 1, cert_1663)]⟩
def cert_86491 : Cert := ⟨86491, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (31, 2, cert_31)]⟩
def cert_86501 : Cert := ⟨86501, 2, [(2, 2, cert_2), (5, 3, cert_5), (173, 1, cert_173)]⟩
def cert_86509 : Cert := ⟨86509, 6, [(2, 2, cert_2), (3, 5, cert_3), (89, 1, cert_89)]⟩
def cert_86531 : Cert := ⟨86531, 2, [(2, 1, cert_2), (5, 1, cert_5), (17, 1, cert_17), (509, 1, cert_509)]⟩
def cert_86533 : Cert := ⟨86533, 2, [(2, 2, cert_2), (3, 1, cert_3), (7211, 1, cert_7211)]⟩
def cert_86539 : Cert := ⟨86539, 3, [(2, 1, cert_2), (3, 1, cert_3), (14423, 1, cert_14423)]⟩
def cert_86573 : Cert := ⟨86573, 2, [(2, 2, cert_2), (23, 1, cert_23), (941, 1, cert_941)]⟩
def cert_86587 : Cert := ⟨86587, 3, [(2, 1, cert_2), (3, 1, cert_3), (14431, 1, cert_14431)]⟩
def cert_86599 : Cert := ⟨86599, 3, [(2, 1, cert_2), (3, 2, cert_3), (17, 1, cert_17), (283, 1, cert_283)]⟩
def cert_86677 : Cert := ⟨86677, 2, [(2, 2, cert_2), (3, 1, cert_3), (31, 1, cert_31), (233, 1, cert_233)]⟩
def cert_86689 : Cert := ⟨86689, 13, [(2, 5, cert_2), (3, 2, cert_3), (7, 1, cert_7), (43, 1, cert_43)]⟩
def cert_86693 : Cert := ⟨86693, 2, [(2, 2, cert_2), (21673, 1, cert_21673)]⟩
def cert_86711 : Cert := ⟨86711, 7, [(2, 1, cert_2), (5, 1, cert_5), (13, 1, cert_13), (23, 1, cert_23), (29, 1, cert_29)]⟩
def cert_86719 : Cert := ⟨86719, 6, [(2, 1, cert_2), (3, 1, cert_3), (97, 1, cert_97), (149, 1, cert_149)]⟩
def cert_86729 : Cert := ⟨86729, 3, [(2, 3, cert_2), (37, 1, cert_37), (293, 1, cert_293)]⟩
def cert_86753 : Cert := ⟨86753, 3, [(2, 5, cert_2), (2711, 1, cert_2711)]⟩
def cert_86767 : Cert := ⟨86767, 3, [(2, 1, cert_2), (3, 1, cert_3), (14461, 1, cert_14461)]⟩
def cert_86771 : Cert := ⟨86771, 6, [(2, 1, cert_2), (5, 1, cert_5), (8677, 1, cert_8677)]⟩
def cert_86783 : Cert := ⟨86783, 5, [(2, 1, cert_2), (43391, 1, cert_43391)]⟩
def cert_86813 : Cert := ⟨86813, 2, [(2, 2, cert_2), (11, 1, cert_11), (1973, 1, cert_1973)]⟩
def cert_86837 : Cert := ⟨86837, 2, [(2, 2, cert_2), (17, 1, cert_17), (1277, 1, cert_1277)]⟩
def cert_86843 : Cert := ⟨86843, 2, [(2, 1, cert_2), (7, 1, cert_7), (6203, 1, cert_6203)]⟩
def cert_86851 : Cert := ⟨86851, 2, [(2, 1, cert_2), (3, 2, cert_3), (5, 2, cert_5), (193, 1, cert_193)]⟩
def cert_86861 : Cert := ⟨86861, 2, [(2, 2, cert_2), (5, 1, cert_5), (43, 1, cert_43), (101, 1, cert_101)]⟩
def cert_86869 : Cert := ⟨86869, 2, [(2, 2, cert_2), (3, 2, cert_3), (19, 1, cert_19), (127, 1, cert_127)]⟩
def cert_86923 : Cert := ⟨86923, 2, [(2, 1, cert_2), (3, 2, cert_3), (11, 1, cert_11), (439, 1, cert_439)]⟩
def cert_86927 : Cert := ⟨86927, 5, [(2, 1, cert_2), (7, 2, cert_7), (887, 1, cert_887)]⟩
def cert_86929 : Cert := ⟨86929, 14, [(2, 4, cert_2), (3, 1, cert_3), (1811, 1, cert_1811)]⟩
def cert_86939 : Cert := ⟨86939, 2, [(2, 1, cert_2), (17, 1, cert_17), (2557, 1, cert_2557)]⟩
def cert_86951 : Cert := ⟨86951, 7, [(2, 1, cert_2), (5, 2, cert_5), (37, 1, cert_37), (47, 1, cert_47)]⟩
def cert_86959 : Cert := ⟨86959, 3, [(2, 1, cert_2), (3, 2, cert_3), (4831, 1, cert_4831)]⟩
def cert_86969 : Cert := ⟨86969, 3, [(2, 3, cert_2), (7, 1, cert_7), (1553, 1, cert_1553)]⟩
def cert_86981 : Cert := ⟨86981, 2, [(2, 2, cert_2), (5, 1, cert_5), (4349, 1, cert_4349)]⟩
def cert_86993 : Cert := ⟨86993, 3, [(2, 4, cert_2), (5437, 1, cert_5437)]⟩
def cert_87011 : Cert := ⟨87011, 2, [(2, 1, cert_2), (5, 1, cert_5), (7, 1, cert_7), (11, 1, cert_11), (113, 1, cert_113)]⟩
def cert_87013 : Cert := ⟨87013, 5, [(2, 2, cert_2), (3, 2, cert_3), (2417, 1, cert_2417)]⟩
def cert_87037 : Cert := ⟨87037, 2, [(2, 2, cert_2), (3, 1, cert_3), (7253, 1, cert_7253)]⟩
def cert_87041 : Cert := ⟨87041, 3, [(2, 10, cert_2), (5, 1, cert_5), (17, 1, cert_17)]⟩
def cert_87049 : Cert := ⟨87049, 19, [(2, 3, cert_2), (3, 3, cert_3), (13, 1, cert_13), (31, 1, cert_31)]⟩
def cert_87071 : Cert := ⟨87071, 17, [(2, 1, cert_2), (5, 1, cert_5), (8707, 1, cert_8707)]⟩
def cert_87083 : Cert := ⟨87083, 2, [(2, 1, cert_2), (43541, 1, cert_43541)]⟩
def cert_87103 : Cert := ⟨87103, 3, [(2, 1, cert_2), (3, 3, cert_3), (1613, 1, cert_1613)]⟩
def cert_87107 : Cert := ⟨87107, 2, [(2, 1, cert_2), (97, 1, cert_97), (449, 1, cert_449)]⟩
def cert_87119 : Cert := ⟨87119, 7, [(2, 1, cert_2), (43, 1, cert_43), (1013, 1, cert_1013)]⟩
def cert_87121 : Cert := ⟨87121, 7, [(2, 4, cert_2), (3, 2, cert_3), (5, 1, cert_5), (11, 2, cert_11)]⟩
def cert_87133 : Cert := ⟨87133, 6, [(2, 2, cert_2), (3, 1, cert_3), (53, 1, cert_53), (137, 1, cert_137)]⟩
def cert_87149 : Cert := ⟨87149, 2, [(2, 2, cert_2), (21787, 1, cert_21787)]⟩
def cert_87151 : Cert := ⟨87151, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 2, cert_5), (7, 1, cert_7), (83, 1, cert_83)]⟩
def cert_87179 : Cert := ⟨87179, 2, [(2, 1, cert_2), (7, 1, cert_7), (13, 1, cert_13), (479, 1, cert_479)]⟩
def cert_87181 : Cert := ⟨87181, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1453, 1, cert_1453)]⟩
def cert_87187 : Cert := ⟨87187, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (1321, 1, cert_1321)]⟩
def cert_87211 : Cert := ⟨87211, 13, [(2, 1, cert_2), (3, 3, cert_3), (5, 1, cert_5), (17, 1, cert_17), (19, 1, cert_19)]⟩
def cert_87221 : Cert := ⟨87221, 10, [(2, 2, cert_2), (5, 1, cert_5), (7, 2, cert_7), (89, 1, cert_89)]⟩
def cert_87223 : Cert := ⟨87223, 3, [(2, 1, cert_2), (3, 1, cert_3), (14537, 1, cert_14537)]⟩
def cert_87251 : Cert := ⟨87251, 2, [(2, 1, cert_2), (5, 3, cert_5), (349, 1, cert_349)]⟩
def cert_87253 : Cert := ⟨87253, 2, [(2, 2, cert_2), (3, 1, cert_3), (11, 1, cert_11), (661, 1, cert_661)]⟩
def cert_87257 : Cert := ⟨87257, 3, [(2, 3, cert_2), (13, 1, cert_13), (839, 1, cert_839)]⟩
def cert_87277 : Cert := ⟨87277, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1039, 1, cert_1039)]⟩
def cert_87281 : Cert := ⟨87281, 3, [(2, 4, cert_2), (5, 1, cert_5), (1091, 1, cert_1091)]⟩
def cert_87293 : Cert := ⟨87293, 2, [(2, 2, cert_2), (139, 1, cert_139), (157, 1, cert_157)]⟩
def cert_87299 : Cert := ⟨87299, 2, [(2, 1, cert_2), (43649, 1, cert_43649)]⟩
def cert_87313 : Cert := ⟨87313, 5, [(2, 4, cert_2), (3, 1, cert_3), (17, 1, cert_17), (107, 1, cert_107)]⟩
def cert_87317 : Cert := ⟨87317, 2, [(2, 2, cert_2), (83, 1, cert_83), (263, 1, cert_263)]⟩
def cert_87323 : Cert := ⟨87323, 2, [(2, 1, cert_2), (43661, 1, cert_43661)]⟩
def cert_87337 : Cert := ⟨87337, 5, [(2, 3, cert_2), (3, 2, cert_3), (1213, 1, cert_1213)]⟩
def cert_87359 : Cert := ⟨87359, 19, [(2, 1, cert_2), (31, 1, cert_31), (1409, 1, cert_1409)]⟩
def cert_87403 : Cert := ⟨87403, 2, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2081, 1, cert_2081)]⟩
def cert_87421 : Cert := ⟨87421, 6, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (31, 1, cert_31), (47, 1, cert_47)]⟩
def cert_87427 : Cert := ⟨87427, 2, [(2, 1, cert_2), (3, 3, cert_3), (1619, 1, cert_1619)]⟩
def cert_87433 : Cert := ⟨87433, 5, [(2, 3, cert_2), (3, 1, cert_3), (3643, 1, cert_3643)]⟩
def cert_87473 : Cert := ⟨87473, 5, [(2, 4, cert_2), (7, 1, cert_7), (11, 1, cert_11), (71, 1, cert_71)]⟩
def cert_87481 : Cert := ⟨87481, 29, [(2, 3, cert_2), (3, 7, cert_3), (5, 1, cert_5)]⟩
def cert_87511 : Cert := ⟨87511, 3, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2917, 1, cert_2917)]⟩
def cert_87517 : Cert := ⟨87517, 2, [(2, 2, cert_2), (3, 2, cert_3), (11, 1, cert_11), (13, 1, cert_13), (17, 1, cert_17)]⟩
def cert_87523 : Cert := ⟨87523, 2, [(2, 1, cert_2), (3, 1, cert_3), (29, 1, cert_29), (503, 1, cert_503)]⟩
def cert_87539 : Cert := ⟨87539, 2, [(2, 1, cert_2), (11, 1, cert_11), (23, 1, cert_23), (173, 1, cert_173)]⟩
def cert_87541 : Cert := ⟨87541, 18, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1459, 1, cert_1459)]⟩
def cert_87547 : Cert := ⟨87547, 2, [(2, 1, cert_2), (3, 1, cert_3), (14591, 1, cert_14591)]⟩
def cert_87553 : Cert := ⟨87553, 5, [(2, 9, cert_2), (3, 2, cert_3), (19, 1, cert_19)]⟩
def cert_87559 : Cert := ⟨87559, 3, [(2, 1, cert_2), (3, 1, cert_3), (14593, 1, cert_14593)]⟩
def cert_87583 : Cert := ⟨87583, 3, [(2, 1, cert_2), (3, 1, cert_3), (11, 1, cert_11), (1327, 1, cert_1327)]⟩
def cert_87587 : Cert := ⟨87587, 2, [(2, 1, cert_2), (43793, 1, cert_43793)]⟩
def cert_87589 : Cert := ⟨87589, 2, [(2, 2, cert_2), (3, 3, cert_3), (811, 1, cert_811)]⟩
def cert_87613 : Cert := ⟨87613, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 2, cert_7), (149, 1, cert_149)]⟩
def cert_87623 : Cert := ⟨87623, 5, [(2, 1, cert_2), (193, 1, cert_193), (227, 1, cert_227)]⟩
def cert_87629 : Cert := ⟨87629, 2, [(2, 2, cert_2), (19, 1, cert_19), (1153, 1, cert_1153)]⟩
def cert_87631 : Cert := ⟨87631, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23), (127, 1, cert_127)]⟩
def cert_87643 : Cert := ⟨87643, 3, [(2, 1, cert_2), (3, 4, cert_3), (541, 1, cert_541)]⟩
def cert_87649 : Cert := ⟨87649, 17, [(2, 5, cert_2), (3, 1, cert_3), (11, 1, cert_11), (83, 1, cert_83)]⟩
def cert_87671 : Cert := ⟨87671, 11, [(2, 1, cert_2), (5, 1, cert_5), (11, 1, cert_11), (797, 1, cert_797)]⟩
def cert_87679 : Cert := ⟨87679, 3, [(2, 1, cert_2), (3, 2, cert_3), (4871, 1, cert_4871)]⟩
def cert_87683 : Cert := ⟨87683, 2, [(2, 1, cert_2), (7, 1, cert_7), (6263, 1, cert_6263)]⟩
def cert_87691 : Cert := ⟨87691, 7, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (37, 1, cert_37), (79, 1, cert_79)]⟩
def cert_87701 : Cert := ⟨87701, 2, [(2, 2, cert_2), (5, 2, cert_5), (877, 1, cert_877)]⟩
def cert_87719 : Cert := ⟨87719, 7, [(2, 1, cert_2), (61, 1, cert_61), (719, 1, cert_719)]⟩
def cert_87721 : Cert := ⟨87721, 11, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (17, 1, cert_17), (43, 1, cert_43)]⟩
def cert_87739 : Cert := ⟨87739, 7, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2089, 1, cert_2089)]⟩
def cert_87743 : Cert := ⟨87743, 5, [(2, 1, cert_2), (19, 1, cert_19), (2309, 1, cert_2309)]⟩
def cert_87751 : Cert := ⟨87751, 3, [(2, 1, cert_2), (3, 3, cert_3), (5, 3, cert_5), (13, 1, cert_13)]⟩
def cert_87767 : Cert := ⟨87767, 5, [(2, 1, cert_2), (7, 1, cert_7), (6269, 1, cert_6269)]⟩
def cert_87793 : Cert := ⟨87793, 5, [(2, 4, cert_2), (3, 1, cert_3), (31, 1, cert_31), (59, 1, cert_59)]⟩
def cert_87797 : Cert := ⟨87797, 2, [(2, 2, cert_2), (47, 1, cert_47), (467, 1, cert_467)]⟩
def cert_87803 : Cert := ⟨87803, 5, [(2, 1, cert_2), (11, 1, cert_11), (13, 1, cert_13), (307, 1, cert_307)]⟩
def cert_87811 : Cert := ⟨87811, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2927, 1, cert_2927)]⟩
def cert_87833 : Cert := ⟨87833, 3, [(2, 3, cert_2), (10979, 1, cert_10979)]⟩
def cert_87853 : Cert := ⟨87853, 2, [(2, 2, cert_2), (3, 1, cert_3), (7321, 1, cert_7321)]⟩
def cert_87887 : Cert := ⟨87887, 5, [(2, 1, cert_2), (43943, 1, cert_43943)]⟩
def cert_87943 : Cert := ⟨87943, 3, [(2, 1, cert_2), (3, 1, cert_3), (14657, 1, cert_14657)]⟩
def cert_87959 : Cert := ⟨87959, 7, [(2, 1, cert_2), (13, 1, cert_13), (17, 1, cert_17), (199, 1, cert_199)]⟩
def cert_87961 : Cert := ⟨87961, 14, [(2, 3, cert_2), (3, 1, cert_3), (5, 1, cert_5), (733, 1, cert_733)]⟩
def cert_87977 : Cert := ⟨87977, 3, [(2, 3, cert_2), (7, 1, cert_7), (1571, 1, cert_1571)]⟩
def cert_87991 : Cert := ⟨87991, 6, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (419, 1, cert_419)]⟩
def cert_88001 : Cert := ⟨88001, 6, [(2, 6, cert_2), (5, 3, cert_5), (11, 1, cert_11)]⟩
def cert_88007 : Cert := ⟨88007, 5, [(2, 1, cert_2), (79, 1, cert_79), (557, 1, cert_557)]⟩
def cert_88019 : Cert := ⟨88019, 2, [(2, 1, cert_2), (7, 1, cert_7), (6287, 1, cert_6287)]⟩
def cert_88037 : Cert := ⟨88037, 2, [(2, 2, cert_2), (13, 1, cert_13), (1693, 1, cert_1693)]⟩
def cert_88069 : Cert := ⟨88069, 2, [(2, 2, cert_2), (3, 1, cert_3), (41, 1, cert_41), (179, 1, cert_179)]⟩
def cert_88079 : Cert := ⟨88079, 31, [(2, 1, cert_2), (47, 1, cert_47), (937, 1, cert_937)]⟩
def cert_88093 : Cert := ⟨88093, 2, [(2, 2, cert_2), (3, 2, cert_3), (2447, 1, cert_2447)]⟩
def cert_88117 : Cert := ⟨88117, 5, [(2, 2, cert_2), (3, 1, cert_3), (7, 1, cert_7), (1049, 1, cert_1049)]⟩
def cert_88169 : Cert := ⟨88169, 3, [(2, 3, cert_2), (103, 1, cert_103), (107, 1, cert_107)]⟩
def cert_88211 : Cert := ⟨88211, 2, [(2, 1, cert_2), (5, 1, cert_5), (8821, 1, cert_8821)]⟩
def cert_88223 : Cert := ⟨88223, 5, [(2, 1, cert_2), (44111, 1, cert_44111)]⟩
def cert_88241 : Cert := ⟨88241, 3, [(2, 4, cert_2), (5, 1, cert_5), (1103, 1, cert_1103)]⟩
def cert_88261 : Cert := ⟨88261, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1471, 1, cert_1471)]⟩
def cert_88289 : Cert := ⟨88289, 3, [(2, 5, cert_2), (31, 1, cert_31), (89, 1, cert_89)]⟩
def cert_88301 : Cert := ⟨88301, 2, [(2, 2, cert_2), (5, 2, cert_5), (883, 1, cert_883)]⟩
def cert_88321 : Cert := ⟨88321, 34, [(2, 8, cert_2), (3, 1, cert_3), (5, 1, cert_5), (23, 1, cert_23)]⟩
def cert_88327 : Cert := ⟨88327, 5, [(2, 1, cert_2), (3, 2, cert_3), (7, 1, cert_7), (701, 1, cert_701)]⟩
def cert_88337 : Cert := ⟨88337, 3, [(2, 4, cert_2), (5521, 1, cert_5521)]⟩
def cert_88339 : Cert := ⟨88339, 3, [(2, 1, cert_2), (3, 1, cert_3), (14723, 1, cert_14723)]⟩
def cert_88379 : Cert := ⟨88379, 2, [(2, 1, cert_2), (44189, 1, cert_44189)]⟩
def cert_88397 : Cert := ⟨88397, 2, [(2, 2, cert_2), (7, 2, cert_7), (11, 1, cert_11), (41, 1, cert_41)]⟩
def cert_88411 : Cert := ⟨88411, 2, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (7, 1, cert_7), (421, 1, cert_421)]⟩
def cert_88423 : Cert := ⟨88423, 6, [(2, 1, cert_2), (3, 1, cert_3), (14737, 1, cert_14737)]⟩
def cert_88427 : Cert := ⟨88427, 2, [(2, 1, cert_2), (13, 1, cert_13), (19, 1, cert_19), (179, 1, cert_179)]⟩
def cert_88463 : Cert := ⟨88463, 5, [(2, 1, cert_2), (11, 1, cert_11), (4021, 1, cert_4021)]⟩
def cert_88469 : Cert := ⟨88469, 2, [(2, 2, cert_2), (17, 1, cert_17), (1301, 1, cert_1301)]⟩
def cert_88471 : Cert := ⟨88471, 11, [(2, 1, cert_2), (3, 2, cert_3), (5, 1, cert_5), (983, 1, cert_983)]⟩
def cert_88493 : Cert := ⟨88493, 2, [(2, 2, cert_2), (22123, 1, cert_22123)]⟩
def cert_88499 : Cert := ⟨88499, 2, [(2, 1, cert_2), (44249, 1, cert_44249)]⟩
def cert_88513 : Cert := ⟨88513, 10, [(2, 6, cert_2), (3, 1, cert_3), (461, 1, cert_461)]⟩
def cert_88523 : Cert := ⟨88523, 2, [(2, 1, cert_2), (7, 1, cert_7), (6323, 1, cert_6323)]⟩
def cert_88589 : Cert := ⟨88589, 2, [(2, 2, cert_2), (22147, 1, cert_22147)]⟩
def cert_88591 : Cert := ⟨88591, 15, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (2953, 1, cert_2953)]⟩
def cert_88607 : Cert := ⟨88607, 5, [(2, 1, cert_2), (7, 1, cert_7), (6329, 1, cert_6329)]⟩
def cert_88609 : Cert := ⟨88609, 17, [(2, 5, cert_2), (3, 1, cert_3), (13, 1, cert_13), (71, 1, cert_71)]⟩
def cert_88643 : Cert := ⟨88643, 2, [(2, 1, cert_2), (23, 1, cert_23), (41, 1, cert_41), (47, 1, cert_47)]⟩
def cert_88651 : Cert := ⟨88651, 3, [(2, 1, cert_2), (3, 2, cert_3), (5, 2, cert_5), (197, 1, cert_197)]⟩
def cert_88661 : Cert := ⟨88661, 2, [(2, 2, cert_2), (5, 1, cert_5), (11, 1, cert_11), (13, 1, cert_13), (31, 1, cert_31)]⟩
def cert_88663 : Cert := ⟨88663, 3, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2111, 1, cert_2111)]⟩
def cert_88667 : Cert := ⟨88667, 2, [(2, 1, cert_2), (43, 1, cert_43), (1031, 1, cert_1031)]⟩
def cert_88721 : Cert := ⟨88721, 3, [(2, 4, cert_2), (5, 1, cert_5), (1109, 1, cert_1109)]⟩
def cert_88741 : Cert := ⟨88741, 2, [(2, 2, cert_2), (3, 2, cert_3), (5, 1, cert_5), (17, 1, cert_17), (29, 1, cert_29)]⟩
def cert_88747 : Cert := ⟨88747, 7, [(2, 1, cert_2), (3, 1, cert_3), (7, 1, cert_7), (2113, 1, cert_2113)]⟩
def cert_88771 : Cert := ⟨88771, 11, [(2, 1, cert_2), (3, 1, cert_3), (5, 1, cert_5), (11, 1, cert_11), (269, 1, cert_269)]⟩
def cert_88789 : Cert := ⟨88789, 2, [(2, 2, cert_2), (3, 1, cert_3), (7, 2, cert_7), (151, 1, cert_151)]⟩
def cert_88793 : Cert := ⟨88793, 3, [(2, 3, cert_2), (11, 1, cert_11), (1009, 1, cert_1009)]⟩
def cert_88799 : Cert := ⟨88799, 7, [(2, 1, cert_2), (29, 1, cert_29), (1531, 1, cert_1531)]⟩
def cert_88801 : Cert := ⟨88801, 7, [(2, 5, cert_2), (3, 1, cert_3), (5, 2, cert_5), (37, 1, cert_37)]⟩
def cert_88811 : Cert := ⟨88811, 2, [(2, 1, cert_2), (5, 1, cert_5), (83, 1, cert_83), (107, 1, cert_107)]⟩
def cert_88813 : Cert := ⟨88813, 5, [(2, 2, cert_2), (3, 2, cert_3), (2467, 1, cert_2467)]⟩
def cert_88817 : Cert := ⟨88817, 3, [(2, 4, cert_2), (7, 1, cert_7), (13, 1, cert_13), (61, 1, cert_61)]⟩
def cert_88819 : Cert := ⟨88819, 2, [(2, 1, cert_2), (3, 1, cert_3), (113, 1, cert_113), (131, 1, cert_131)]⟩
def cert_88843 : Cert := ⟨88843, 2, [(2, 1, cert_2), (3, 1, cert_3), (13, 1, cert_13), (17, 1, cert_17), (67, 1, cert_67)]⟩
def cert_88853 : Cert := ⟨88853, 2, [(2, 2, cert_2), (97, 1, cert_97), (229, 1, cert_229)]⟩
def cert_88861 : Cert := ⟨88861, 2, [(2, 2, cert_2), (3, 1, cert_3), (5, 1, cert_5), (1481, 1, cert_1481)]⟩
def cert_88867 : Cert := ⟨88867, 2, [(2, 1, cert_2), (3, 2, cert_3), (4937, 1, cert_4937)]⟩
def cert_88873 : Cert := ⟨88873, 15, [(2, 3, cert_2), (3, 1, cert_3), (7, 1, cert_7), (23, 2, cert_23)]⟩
theorem prime_75269 : Nat.Prime 75269 := prime_of_valid (c := cert_75269) (by decide)
theorem prime_75289 : Nat.Prime 75289 := prime_of_valid (c := cert_75289) (by decide)
theorem prime_75307 : Nat.Prime 75307 := prime_of_valid (c := cert_75307) (by decide)
theorem prime_75323 : Nat.Prime 75323 := prime_of_valid (c := cert_75323) (by decide)
theorem prime_75329 : Nat.Prime 75329 := prime_of_valid (c := cert_75329) (by decide)
theorem prime_75347 : Nat.Prime 75347 := prime_of_valid (c := cert_75347) (by decide)
theorem prime_75353 : Nat.Prime 75353 := prime_of_valid (c := cert_75353) (by decide)
theorem prime_75367 : Nat.Prime 75367 := prime_of_valid (c := cert_75367) (by decide)
theorem prime_75391 : Nat.Prime 75391 := prime_of_valid (c := cert_75391) (by decide)
theorem prime_75401 : Nat.Prime 75401 := prime_of_valid (c := cert_75401) (by decide)
theorem prime_75403 : Nat.Prime 75403 := prime_of_valid (c := cert_75403) (by decide)
theorem prime_75407 : Nat.Prime 75407 := prime_of_valid (c := cert_75407) (by decide)
theorem prime_75431 : Nat.Prime 75431 := prime_of_valid (c := cert_75431) (by decide)
theorem prime_75437 : Nat.Prime 75437 := prime_of_valid (c := cert_75437) (by decide)
theorem prime_75479 : Nat.Prime 75479 := prime_of_valid (c := cert_75479) (by decide)
theorem prime_75503 : Nat.Prime 75503 := prime_of_valid (c := cert_75503) (by decide)
theorem prime_75511 : Nat.Prime 75511 := prime_of_valid (c := cert_75511) (by decide)
theorem prime_75521 : Nat.Prime 75521 := prime_of_valid (c := cert_75521) (by decide)
theorem prime_75533 : Nat.Prime 75533 := prime_of_valid (c := cert_75533) (by decide)
theorem prime_75539 : Nat.Prime 75539 := prime_of_valid (c := cert_75539) (by decide)
theorem prime_75541 : Nat.Prime 75541 := prime_of_valid (c := cert_75541) (by decide)
theorem prime_75553 : Nat.Prime 75553 := prime_of_valid (c := cert_75553) (by decide)
theorem prime_75571 : Nat.Prime 75571 := prime_of_valid (c := cert_75571) (by decide)
theorem prime_75577 : Nat.Prime 75577 := prime_of_valid (c := cert_75577) (by decide)
theorem prime_75583 : Nat.Prime 75583 := prime_of_valid (c := cert_75583) (by decide)
theorem prime_75611 : Nat.Prime 75611 := prime_of_valid (c := cert_75611) (by decide)
theorem prime_75617 : Nat.Prime 75617 := prime_of_valid (c := cert_75617) (by decide)
theorem prime_75619 : Nat.Prime 75619 := prime_of_valid (c := cert_75619) (by decide)
theorem prime_75629 : Nat.Prime 75629 := prime_of_valid (c := cert_75629) (by decide)
theorem prime_75641 : Nat.Prime 75641 := prime_of_valid (c := cert_75641) (by decide)
theorem prime_75659 : Nat.Prime 75659 := prime_of_valid (c := cert_75659) (by decide)
theorem prime_75683 : Nat.Prime 75683 := prime_of_valid (c := cert_75683) (by decide)
theorem prime_75689 : Nat.Prime 75689 := prime_of_valid (c := cert_75689) (by decide)
theorem prime_75707 : Nat.Prime 75707 := prime_of_valid (c := cert_75707) (by decide)
theorem prime_75709 : Nat.Prime 75709 := prime_of_valid (c := cert_75709) (by decide)
theorem prime_75721 : Nat.Prime 75721 := prime_of_valid (c := cert_75721) (by decide)
theorem prime_75731 : Nat.Prime 75731 := prime_of_valid (c := cert_75731) (by decide)
theorem prime_75743 : Nat.Prime 75743 := prime_of_valid (c := cert_75743) (by decide)
theorem prime_75767 : Nat.Prime 75767 := prime_of_valid (c := cert_75767) (by decide)
theorem prime_75773 : Nat.Prime 75773 := prime_of_valid (c := cert_75773) (by decide)
theorem prime_75781 : Nat.Prime 75781 := prime_of_valid (c := cert_75781) (by decide)
theorem prime_75787 : Nat.Prime 75787 := prime_of_valid (c := cert_75787) (by decide)
theorem prime_75793 : Nat.Prime 75793 := prime_of_valid (c := cert_75793) (by decide)
theorem prime_75797 : Nat.Prime 75797 := prime_of_valid (c := cert_75797) (by decide)
theorem prime_75821 : Nat.Prime 75821 := prime_of_valid (c := cert_75821) (by decide)
theorem prime_75833 : Nat.Prime 75833 := prime_of_valid (c := cert_75833) (by decide)
theorem prime_75853 : Nat.Prime 75853 := prime_of_valid (c := cert_75853) (by decide)
theorem prime_75883 : Nat.Prime 75883 := prime_of_valid (c := cert_75883) (by decide)
theorem prime_75913 : Nat.Prime 75913 := prime_of_valid (c := cert_75913) (by decide)
theorem prime_75931 : Nat.Prime 75931 := prime_of_valid (c := cert_75931) (by decide)
theorem prime_75937 : Nat.Prime 75937 := prime_of_valid (c := cert_75937) (by decide)
theorem prime_75941 : Nat.Prime 75941 := prime_of_valid (c := cert_75941) (by decide)
theorem prime_75979 : Nat.Prime 75979 := prime_of_valid (c := cert_75979) (by decide)
theorem prime_75983 : Nat.Prime 75983 := prime_of_valid (c := cert_75983) (by decide)
theorem prime_75989 : Nat.Prime 75989 := prime_of_valid (c := cert_75989) (by decide)
theorem prime_75991 : Nat.Prime 75991 := prime_of_valid (c := cert_75991) (by decide)
theorem prime_76001 : Nat.Prime 76001 := prime_of_valid (c := cert_76001) (by decide)
theorem prime_76003 : Nat.Prime 76003 := prime_of_valid (c := cert_76003) (by decide)
theorem prime_76031 : Nat.Prime 76031 := prime_of_valid (c := cert_76031) (by decide)
theorem prime_76079 : Nat.Prime 76079 := prime_of_valid (c := cert_76079) (by decide)
theorem prime_76081 : Nat.Prime 76081 := prime_of_valid (c := cert_76081) (by decide)
theorem prime_76091 : Nat.Prime 76091 := prime_of_valid (c := cert_76091) (by decide)
theorem prime_76099 : Nat.Prime 76099 := prime_of_valid (c := cert_76099) (by decide)
theorem prime_76123 : Nat.Prime 76123 := prime_of_valid (c := cert_76123) (by decide)
theorem prime_76129 : Nat.Prime 76129 := prime_of_valid (c := cert_76129) (by decide)
theorem prime_76147 : Nat.Prime 76147 := prime_of_valid (c := cert_76147) (by decide)
theorem prime_76157 : Nat.Prime 76157 := prime_of_valid (c := cert_76157) (by decide)
theorem prime_76159 : Nat.Prime 76159 := prime_of_valid (c := cert_76159) (by decide)
theorem prime_76163 : Nat.Prime 76163 := prime_of_valid (c := cert_76163) (by decide)
theorem prime_76207 : Nat.Prime 76207 := prime_of_valid (c := cert_76207) (by decide)
theorem prime_76213 : Nat.Prime 76213 := prime_of_valid (c := cert_76213) (by decide)
theorem prime_76243 : Nat.Prime 76243 := prime_of_valid (c := cert_76243) (by decide)
theorem prime_76249 : Nat.Prime 76249 := prime_of_valid (c := cert_76249) (by decide)
theorem prime_76253 : Nat.Prime 76253 := prime_of_valid (c := cert_76253) (by decide)
theorem prime_76259 : Nat.Prime 76259 := prime_of_valid (c := cert_76259) (by decide)
theorem prime_76261 : Nat.Prime 76261 := prime_of_valid (c := cert_76261) (by decide)
theorem prime_76283 : Nat.Prime 76283 := prime_of_valid (c := cert_76283) (by decide)
theorem prime_76289 : Nat.Prime 76289 := prime_of_valid (c := cert_76289) (by decide)
theorem prime_76303 : Nat.Prime 76303 := prime_of_valid (c := cert_76303) (by decide)
theorem prime_76333 : Nat.Prime 76333 := prime_of_valid (c := cert_76333) (by decide)
theorem prime_76343 : Nat.Prime 76343 := prime_of_valid (c := cert_76343) (by decide)
theorem prime_76367 : Nat.Prime 76367 := prime_of_valid (c := cert_76367) (by decide)
theorem prime_76369 : Nat.Prime 76369 := prime_of_valid (c := cert_76369) (by decide)
theorem prime_76387 : Nat.Prime 76387 := prime_of_valid (c := cert_76387) (by decide)
theorem prime_76403 : Nat.Prime 76403 := prime_of_valid (c := cert_76403) (by decide)
theorem prime_76421 : Nat.Prime 76421 := prime_of_valid (c := cert_76421) (by decide)
theorem prime_76423 : Nat.Prime 76423 := prime_of_valid (c := cert_76423) (by decide)
theorem prime_76441 : Nat.Prime 76441 := prime_of_valid (c := cert_76441) (by decide)
theorem prime_76471 : Nat.Prime 76471 := prime_of_valid (c := cert_76471) (by decide)
theorem prime_76481 : Nat.Prime 76481 := prime_of_valid (c := cert_76481) (by decide)
theorem prime_76487 : Nat.Prime 76487 := prime_of_valid (c := cert_76487) (by decide)
theorem prime_76493 : Nat.Prime 76493 := prime_of_valid (c := cert_76493) (by decide)
theorem prime_76507 : Nat.Prime 76507 := prime_of_valid (c := cert_76507) (by decide)
theorem prime_76511 : Nat.Prime 76511 := prime_of_valid (c := cert_76511) (by decide)
theorem prime_76519 : Nat.Prime 76519 := prime_of_valid (c := cert_76519) (by decide)
theorem prime_76537 : Nat.Prime 76537 := prime_of_valid (c := cert_76537) (by decide)
theorem prime_76543 : Nat.Prime 76543 := prime_of_valid (c := cert_76543) (by decide)
theorem prime_76579 : Nat.Prime 76579 := prime_of_valid (c := cert_76579) (by decide)
theorem prime_76597 : Nat.Prime 76597 := prime_of_valid (c := cert_76597) (by decide)
theorem prime_76607 : Nat.Prime 76607 := prime_of_valid (c := cert_76607) (by decide)
theorem prime_76631 : Nat.Prime 76631 := prime_of_valid (c := cert_76631) (by decide)
theorem prime_76649 : Nat.Prime 76649 := prime_of_valid (c := cert_76649) (by decide)
theorem prime_76667 : Nat.Prime 76667 := prime_of_valid (c := cert_76667) (by decide)
theorem prime_76673 : Nat.Prime 76673 := prime_of_valid (c := cert_76673) (by decide)
theorem prime_76679 : Nat.Prime 76679 := prime_of_valid (c := cert_76679) (by decide)
theorem prime_76717 : Nat.Prime 76717 := prime_of_valid (c := cert_76717) (by decide)
theorem prime_76733 : Nat.Prime 76733 := prime_of_valid (c := cert_76733) (by decide)
theorem prime_76757 : Nat.Prime 76757 := prime_of_valid (c := cert_76757) (by decide)
theorem prime_76771 : Nat.Prime 76771 := prime_of_valid (c := cert_76771) (by decide)
theorem prime_76777 : Nat.Prime 76777 := prime_of_valid (c := cert_76777) (by decide)
theorem prime_76781 : Nat.Prime 76781 := prime_of_valid (c := cert_76781) (by decide)
theorem prime_76819 : Nat.Prime 76819 := prime_of_valid (c := cert_76819) (by decide)
theorem prime_76829 : Nat.Prime 76829 := prime_of_valid (c := cert_76829) (by decide)
theorem prime_76831 : Nat.Prime 76831 := prime_of_valid (c := cert_76831) (by decide)
theorem prime_76837 : Nat.Prime 76837 := prime_of_valid (c := cert_76837) (by decide)
theorem prime_76847 : Nat.Prime 76847 := prime_of_valid (c := cert_76847) (by decide)
theorem prime_76871 : Nat.Prime 76871 := prime_of_valid (c := cert_76871) (by decide)
theorem prime_76873 : Nat.Prime 76873 := prime_of_valid (c := cert_76873) (by decide)
theorem prime_76907 : Nat.Prime 76907 := prime_of_valid (c := cert_76907) (by decide)
theorem prime_76919 : Nat.Prime 76919 := prime_of_valid (c := cert_76919) (by decide)
theorem prime_76943 : Nat.Prime 76943 := prime_of_valid (c := cert_76943) (by decide)
theorem prime_76949 : Nat.Prime 76949 := prime_of_valid (c := cert_76949) (by decide)
theorem prime_76963 : Nat.Prime 76963 := prime_of_valid (c := cert_76963) (by decide)
theorem prime_76991 : Nat.Prime 76991 := prime_of_valid (c := cert_76991) (by decide)
theorem prime_77003 : Nat.Prime 77003 := prime_of_valid (c := cert_77003) (by decide)
theorem prime_77017 : Nat.Prime 77017 := prime_of_valid (c := cert_77017) (by decide)
theorem prime_77023 : Nat.Prime 77023 := prime_of_valid (c := cert_77023) (by decide)
theorem prime_77029 : Nat.Prime 77029 := prime_of_valid (c := cert_77029) (by decide)
theorem prime_77041 : Nat.Prime 77041 := prime_of_valid (c := cert_77041) (by decide)
theorem prime_77069 : Nat.Prime 77069 := prime_of_valid (c := cert_77069) (by decide)
theorem prime_77081 : Nat.Prime 77081 := prime_of_valid (c := cert_77081) (by decide)
theorem prime_77093 : Nat.Prime 77093 := prime_of_valid (c := cert_77093) (by decide)
theorem prime_77101 : Nat.Prime 77101 := prime_of_valid (c := cert_77101) (by decide)
theorem prime_77137 : Nat.Prime 77137 := prime_of_valid (c := cert_77137) (by decide)
theorem prime_77141 : Nat.Prime 77141 := prime_of_valid (c := cert_77141) (by decide)
theorem prime_77153 : Nat.Prime 77153 := prime_of_valid (c := cert_77153) (by decide)
theorem prime_77167 : Nat.Prime 77167 := prime_of_valid (c := cert_77167) (by decide)
theorem prime_77171 : Nat.Prime 77171 := prime_of_valid (c := cert_77171) (by decide)
theorem prime_77191 : Nat.Prime 77191 := prime_of_valid (c := cert_77191) (by decide)
theorem prime_77201 : Nat.Prime 77201 := prime_of_valid (c := cert_77201) (by decide)
theorem prime_77213 : Nat.Prime 77213 := prime_of_valid (c := cert_77213) (by decide)
theorem prime_77237 : Nat.Prime 77237 := prime_of_valid (c := cert_77237) (by decide)
theorem prime_77239 : Nat.Prime 77239 := prime_of_valid (c := cert_77239) (by decide)
theorem prime_77243 : Nat.Prime 77243 := prime_of_valid (c := cert_77243) (by decide)
theorem prime_77261 : Nat.Prime 77261 := prime_of_valid (c := cert_77261) (by decide)
theorem prime_77263 : Nat.Prime 77263 := prime_of_valid (c := cert_77263) (by decide)
theorem prime_77267 : Nat.Prime 77267 := prime_of_valid (c := cert_77267) (by decide)
theorem prime_77269 : Nat.Prime 77269 := prime_of_valid (c := cert_77269) (by decide)
theorem prime_77279 : Nat.Prime 77279 := prime_of_valid (c := cert_77279) (by decide)
theorem prime_77291 : Nat.Prime 77291 := prime_of_valid (c := cert_77291) (by decide)
theorem prime_77317 : Nat.Prime 77317 := prime_of_valid (c := cert_77317) (by decide)
theorem prime_77323 : Nat.Prime 77323 := prime_of_valid (c := cert_77323) (by decide)
theorem prime_77347 : Nat.Prime 77347 := prime_of_valid (c := cert_77347) (by decide)
theorem prime_77351 : Nat.Prime 77351 := prime_of_valid (c := cert_77351) (by decide)
theorem prime_77359 : Nat.Prime 77359 := prime_of_valid (c := cert_77359) (by decide)
theorem prime_77369 : Nat.Prime 77369 := prime_of_valid (c := cert_77369) (by decide)
theorem prime_77377 : Nat.Prime 77377 := prime_of_valid (c := cert_77377) (by decide)
theorem prime_77383 : Nat.Prime 77383 := prime_of_valid (c := cert_77383) (by decide)
theorem prime_77417 : Nat.Prime 77417 := prime_of_valid (c := cert_77417) (by decide)
theorem prime_77419 : Nat.Prime 77419 := prime_of_valid (c := cert_77419) (by decide)
theorem prime_77431 : Nat.Prime 77431 := prime_of_valid (c := cert_77431) (by decide)
theorem prime_77447 : Nat.Prime 77447 := prime_of_valid (c := cert_77447) (by decide)
theorem prime_77471 : Nat.Prime 77471 := prime_of_valid (c := cert_77471) (by decide)
theorem prime_77477 : Nat.Prime 77477 := prime_of_valid (c := cert_77477) (by decide)
theorem prime_77479 : Nat.Prime 77479 := prime_of_valid (c := cert_77479) (by decide)
theorem prime_77489 : Nat.Prime 77489 := prime_of_valid (c := cert_77489) (by decide)
theorem prime_77491 : Nat.Prime 77491 := prime_of_valid (c := cert_77491) (by decide)
theorem prime_77509 : Nat.Prime 77509 := prime_of_valid (c := cert_77509) (by decide)
theorem prime_77513 : Nat.Prime 77513 := prime_of_valid (c := cert_77513) (by decide)
theorem prime_77521 : Nat.Prime 77521 := prime_of_valid (c := cert_77521) (by decide)
theorem prime_77527 : Nat.Prime 77527 := prime_of_valid (c := cert_77527) (by decide)
theorem prime_77543 : Nat.Prime 77543 := prime_of_valid (c := cert_77543) (by decide)
theorem prime_77549 : Nat.Prime 77549 := prime_of_valid (c := cert_77549) (by decide)
theorem prime_77551 : Nat.Prime 77551 := prime_of_valid (c := cert_77551) (by decide)
theorem prime_77557 : Nat.Prime 77557 := prime_of_valid (c := cert_77557) (by decide)
theorem prime_77563 : Nat.Prime 77563 := prime_of_valid (c := cert_77563) (by decide)
theorem prime_77569 : Nat.Prime 77569 := prime_of_valid (c := cert_77569) (by decide)
theorem prime_77587 : Nat.Prime 77587 := prime_of_valid (c := cert_77587) (by decide)
theorem prime_77611 : Nat.Prime 77611 := prime_of_valid (c := cert_77611) (by decide)
theorem prime_77621 : Nat.Prime 77621 := prime_of_valid (c := cert_77621) (by decide)
theorem prime_77641 : Nat.Prime 77641 := prime_of_valid (c := cert_77641) (by decide)
theorem prime_77647 : Nat.Prime 77647 := prime_of_valid (c := cert_77647) (by decide)
theorem prime_77659 : Nat.Prime 77659 := prime_of_valid (c := cert_77659) (by decide)
theorem prime_77681 : Nat.Prime 77681 := prime_of_valid (c := cert_77681) (by decide)
theorem prime_77687 : Nat.Prime 77687 := prime_of_valid (c := cert_77687) (by decide)
theorem prime_77699 : Nat.Prime 77699 := prime_of_valid (c := cert_77699) (by decide)
theorem prime_77711 : Nat.Prime 77711 := prime_of_valid (c := cert_77711) (by decide)
theorem prime_77713 : Nat.Prime 77713 := prime_of_valid (c := cert_77713) (by decide)
theorem prime_77719 : Nat.Prime 77719 := prime_of_valid (c := cert_77719) (by decide)
theorem prime_77723 : Nat.Prime 77723 := prime_of_valid (c := cert_77723) (by decide)
theorem prime_77731 : Nat.Prime 77731 := prime_of_valid (c := cert_77731) (by decide)
theorem prime_77743 : Nat.Prime 77743 := prime_of_valid (c := cert_77743) (by decide)
theorem prime_77747 : Nat.Prime 77747 := prime_of_valid (c := cert_77747) (by decide)
theorem prime_77761 : Nat.Prime 77761 := prime_of_valid (c := cert_77761) (by decide)
theorem prime_77773 : Nat.Prime 77773 := prime_of_valid (c := cert_77773) (by decide)
theorem prime_77783 : Nat.Prime 77783 := prime_of_valid (c := cert_77783) (by decide)
theorem prime_77797 : Nat.Prime 77797 := prime_of_valid (c := cert_77797) (by decide)
theorem prime_77801 : Nat.Prime 77801 := prime_of_valid (c := cert_77801) (by decide)
theorem prime_77813 : Nat.Prime 77813 := prime_of_valid (c := cert_77813) (by decide)
theorem prime_77839 : Nat.Prime 77839 := prime_of_valid (c := cert_77839) (by decide)
theorem prime_77849 : Nat.Prime 77849 := prime_of_valid (c := cert_77849) (by decide)
theorem prime_77863 : Nat.Prime 77863 := prime_of_valid (c := cert_77863) (by decide)
theorem prime_77867 : Nat.Prime 77867 := prime_of_valid (c := cert_77867) (by decide)
theorem prime_77893 : Nat.Prime 77893 := prime_of_valid (c := cert_77893) (by decide)
theorem prime_77929 : Nat.Prime 77929 := prime_of_valid (c := cert_77929) (by decide)
theorem prime_77933 : Nat.Prime 77933 := prime_of_valid (c := cert_77933) (by decide)
theorem prime_77951 : Nat.Prime 77951 := prime_of_valid (c := cert_77951) (by decide)
theorem prime_77969 : Nat.Prime 77969 := prime_of_valid (c := cert_77969) (by decide)
theorem prime_77977 : Nat.Prime 77977 := prime_of_valid (c := cert_77977) (by decide)
theorem prime_77983 : Nat.Prime 77983 := prime_of_valid (c := cert_77983) (by decide)
theorem prime_77999 : Nat.Prime 77999 := prime_of_valid (c := cert_77999) (by decide)
theorem prime_78007 : Nat.Prime 78007 := prime_of_valid (c := cert_78007) (by decide)
theorem prime_78017 : Nat.Prime 78017 := prime_of_valid (c := cert_78017) (by decide)
theorem prime_78031 : Nat.Prime 78031 := prime_of_valid (c := cert_78031) (by decide)
theorem prime_78041 : Nat.Prime 78041 := prime_of_valid (c := cert_78041) (by decide)
theorem prime_78049 : Nat.Prime 78049 := prime_of_valid (c := cert_78049) (by decide)
theorem prime_78059 : Nat.Prime 78059 := prime_of_valid (c := cert_78059) (by decide)
theorem prime_78079 : Nat.Prime 78079 := prime_of_valid (c := cert_78079) (by decide)
theorem prime_78101 : Nat.Prime 78101 := prime_of_valid (c := cert_78101) (by decide)
theorem prime_78121 : Nat.Prime 78121 := prime_of_valid (c := cert_78121) (by decide)
theorem prime_78139 : Nat.Prime 78139 := prime_of_valid (c := cert_78139) (by decide)
theorem prime_78157 : Nat.Prime 78157 := prime_of_valid (c := cert_78157) (by decide)
theorem prime_78163 : Nat.Prime 78163 := prime_of_valid (c := cert_78163) (by decide)
theorem prime_78167 : Nat.Prime 78167 := prime_of_valid (c := cert_78167) (by decide)
theorem prime_78173 : Nat.Prime 78173 := prime_of_valid (c := cert_78173) (by decide)
theorem prime_78179 : Nat.Prime 78179 := prime_of_valid (c := cert_78179) (by decide)
theorem prime_78191 : Nat.Prime 78191 := prime_of_valid (c := cert_78191) (by decide)
theorem prime_78193 : Nat.Prime 78193 := prime_of_valid (c := cert_78193) (by decide)
theorem prime_78203 : Nat.Prime 78203 := prime_of_valid (c := cert_78203) (by decide)
theorem prime_78233 : Nat.Prime 78233 := prime_of_valid (c := cert_78233) (by decide)
theorem prime_78241 : Nat.Prime 78241 := prime_of_valid (c := cert_78241) (by decide)
theorem prime_78259 : Nat.Prime 78259 := prime_of_valid (c := cert_78259) (by decide)
theorem prime_78277 : Nat.Prime 78277 := prime_of_valid (c := cert_78277) (by decide)
theorem prime_78283 : Nat.Prime 78283 := prime_of_valid (c := cert_78283) (by decide)
theorem prime_78301 : Nat.Prime 78301 := prime_of_valid (c := cert_78301) (by decide)
theorem prime_78307 : Nat.Prime 78307 := prime_of_valid (c := cert_78307) (by decide)
theorem prime_78311 : Nat.Prime 78311 := prime_of_valid (c := cert_78311) (by decide)
theorem prime_78317 : Nat.Prime 78317 := prime_of_valid (c := cert_78317) (by decide)
theorem prime_78341 : Nat.Prime 78341 := prime_of_valid (c := cert_78341) (by decide)
theorem prime_78347 : Nat.Prime 78347 := prime_of_valid (c := cert_78347) (by decide)
theorem prime_78367 : Nat.Prime 78367 := prime_of_valid (c := cert_78367) (by decide)
theorem prime_78401 : Nat.Prime 78401 := prime_of_valid (c := cert_78401) (by decide)
theorem prime_78427 : Nat.Prime 78427 := prime_of_valid (c := cert_78427) (by decide)
theorem prime_78437 : Nat.Prime 78437 := prime_of_valid (c := cert_78437) (by decide)
theorem prime_78479 : Nat.Prime 78479 := prime_of_valid (c := cert_78479) (by decide)
theorem prime_78487 : Nat.Prime 78487 := prime_of_valid (c := cert_78487) (by decide)
theorem prime_78497 : Nat.Prime 78497 := prime_of_valid (c := cert_78497) (by decide)
theorem prime_78509 : Nat.Prime 78509 := prime_of_valid (c := cert_78509) (by decide)
theorem prime_78511 : Nat.Prime 78511 := prime_of_valid (c := cert_78511) (by decide)
theorem prime_78517 : Nat.Prime 78517 := prime_of_valid (c := cert_78517) (by decide)
theorem prime_78539 : Nat.Prime 78539 := prime_of_valid (c := cert_78539) (by decide)
theorem prime_78553 : Nat.Prime 78553 := prime_of_valid (c := cert_78553) (by decide)
theorem prime_78569 : Nat.Prime 78569 := prime_of_valid (c := cert_78569) (by decide)
theorem prime_78571 : Nat.Prime 78571 := prime_of_valid (c := cert_78571) (by decide)
theorem prime_78583 : Nat.Prime 78583 := prime_of_valid (c := cert_78583) (by decide)
theorem prime_78593 : Nat.Prime 78593 := prime_of_valid (c := cert_78593) (by decide)
theorem prime_78607 : Nat.Prime 78607 := prime_of_valid (c := cert_78607) (by decide)
theorem prime_78623 : Nat.Prime 78623 := prime_of_valid (c := cert_78623) (by decide)
theorem prime_78643 : Nat.Prime 78643 := prime_of_valid (c := cert_78643) (by decide)
theorem prime_78649 : Nat.Prime 78649 := prime_of_valid (c := cert_78649) (by decide)
theorem prime_78653 : Nat.Prime 78653 := prime_of_valid (c := cert_78653) (by decide)
theorem prime_78691 : Nat.Prime 78691 := prime_of_valid (c := cert_78691) (by decide)
theorem prime_78707 : Nat.Prime 78707 := prime_of_valid (c := cert_78707) (by decide)
theorem prime_78721 : Nat.Prime 78721 := prime_of_valid (c := cert_78721) (by decide)
theorem prime_78737 : Nat.Prime 78737 := prime_of_valid (c := cert_78737) (by decide)
theorem prime_78779 : Nat.Prime 78779 := prime_of_valid (c := cert_78779) (by decide)
theorem prime_78781 : Nat.Prime 78781 := prime_of_valid (c := cert_78781) (by decide)
theorem prime_78797 : Nat.Prime 78797 := prime_of_valid (c := cert_78797) (by decide)
theorem prime_78823 : Nat.Prime 78823 := prime_of_valid (c := cert_78823) (by decide)
theorem prime_78839 : Nat.Prime 78839 := prime_of_valid (c := cert_78839) (by decide)
theorem prime_78853 : Nat.Prime 78853 := prime_of_valid (c := cert_78853) (by decide)
theorem prime_78857 : Nat.Prime 78857 := prime_of_valid (c := cert_78857) (by decide)
theorem prime_78877 : Nat.Prime 78877 := prime_of_valid (c := cert_78877) (by decide)
theorem prime_78887 : Nat.Prime 78887 := prime_of_valid (c := cert_78887) (by decide)
theorem prime_78889 : Nat.Prime 78889 := prime_of_valid (c := cert_78889) (by decide)
theorem prime_78901 : Nat.Prime 78901 := prime_of_valid (c := cert_78901) (by decide)
theorem prime_78919 : Nat.Prime 78919 := prime_of_valid (c := cert_78919) (by decide)
theorem prime_78941 : Nat.Prime 78941 := prime_of_valid (c := cert_78941) (by decide)
theorem prime_78977 : Nat.Prime 78977 := prime_of_valid (c := cert_78977) (by decide)
theorem prime_78989 : Nat.Prime 78989 := prime_of_valid (c := cert_78989) (by decide)
theorem prime_79031 : Nat.Prime 79031 := prime_of_valid (c := cert_79031) (by decide)
theorem prime_79039 : Nat.Prime 79039 := prime_of_valid (c := cert_79039) (by decide)
theorem prime_79043 : Nat.Prime 79043 := prime_of_valid (c := cert_79043) (by decide)
theorem prime_79063 : Nat.Prime 79063 := prime_of_valid (c := cert_79063) (by decide)
theorem prime_79087 : Nat.Prime 79087 := prime_of_valid (c := cert_79087) (by decide)
theorem prime_79103 : Nat.Prime 79103 := prime_of_valid (c := cert_79103) (by decide)
theorem prime_79111 : Nat.Prime 79111 := prime_of_valid (c := cert_79111) (by decide)
theorem prime_79133 : Nat.Prime 79133 := prime_of_valid (c := cert_79133) (by decide)
theorem prime_79147 : Nat.Prime 79147 := prime_of_valid (c := cert_79147) (by decide)
theorem prime_79151 : Nat.Prime 79151 := prime_of_valid (c := cert_79151) (by decide)
theorem prime_79159 : Nat.Prime 79159 := prime_of_valid (c := cert_79159) (by decide)
theorem prime_79181 : Nat.Prime 79181 := prime_of_valid (c := cert_79181) (by decide)
theorem prime_79187 : Nat.Prime 79187 := prime_of_valid (c := cert_79187) (by decide)
theorem prime_79193 : Nat.Prime 79193 := prime_of_valid (c := cert_79193) (by decide)
theorem prime_79201 : Nat.Prime 79201 := prime_of_valid (c := cert_79201) (by decide)
theorem prime_79229 : Nat.Prime 79229 := prime_of_valid (c := cert_79229) (by decide)
theorem prime_79231 : Nat.Prime 79231 := prime_of_valid (c := cert_79231) (by decide)
theorem prime_79259 : Nat.Prime 79259 := prime_of_valid (c := cert_79259) (by decide)
theorem prime_79273 : Nat.Prime 79273 := prime_of_valid (c := cert_79273) (by decide)
theorem prime_79279 : Nat.Prime 79279 := prime_of_valid (c := cert_79279) (by decide)
theorem prime_79283 : Nat.Prime 79283 := prime_of_valid (c := cert_79283) (by decide)
theorem prime_79309 : Nat.Prime 79309 := prime_of_valid (c := cert_79309) (by decide)
theorem prime_79319 : Nat.Prime 79319 := prime_of_valid (c := cert_79319) (by decide)
theorem prime_79333 : Nat.Prime 79333 := prime_of_valid (c := cert_79333) (by decide)
theorem prime_79337 : Nat.Prime 79337 := prime_of_valid (c := cert_79337) (by decide)
theorem prime_79349 : Nat.Prime 79349 := prime_of_valid (c := cert_79349) (by decide)
theorem prime_79357 : Nat.Prime 79357 := prime_of_valid (c := cert_79357) (by decide)
theorem prime_79367 : Nat.Prime 79367 := prime_of_valid (c := cert_79367) (by decide)
theorem prime_79379 : Nat.Prime 79379 := prime_of_valid (c := cert_79379) (by decide)
theorem prime_79393 : Nat.Prime 79393 := prime_of_valid (c := cert_79393) (by decide)
theorem prime_79397 : Nat.Prime 79397 := prime_of_valid (c := cert_79397) (by decide)
theorem prime_79411 : Nat.Prime 79411 := prime_of_valid (c := cert_79411) (by decide)
theorem prime_79423 : Nat.Prime 79423 := prime_of_valid (c := cert_79423) (by decide)
theorem prime_79427 : Nat.Prime 79427 := prime_of_valid (c := cert_79427) (by decide)
theorem prime_79433 : Nat.Prime 79433 := prime_of_valid (c := cert_79433) (by decide)
theorem prime_79493 : Nat.Prime 79493 := prime_of_valid (c := cert_79493) (by decide)
theorem prime_79537 : Nat.Prime 79537 := prime_of_valid (c := cert_79537) (by decide)
theorem prime_79559 : Nat.Prime 79559 := prime_of_valid (c := cert_79559) (by decide)
theorem prime_79561 : Nat.Prime 79561 := prime_of_valid (c := cert_79561) (by decide)
theorem prime_79579 : Nat.Prime 79579 := prime_of_valid (c := cert_79579) (by decide)
theorem prime_79589 : Nat.Prime 79589 := prime_of_valid (c := cert_79589) (by decide)
theorem prime_79601 : Nat.Prime 79601 := prime_of_valid (c := cert_79601) (by decide)
theorem prime_79609 : Nat.Prime 79609 := prime_of_valid (c := cert_79609) (by decide)
theorem prime_79613 : Nat.Prime 79613 := prime_of_valid (c := cert_79613) (by decide)
theorem prime_79621 : Nat.Prime 79621 := prime_of_valid (c := cert_79621) (by decide)
theorem prime_79627 : Nat.Prime 79627 := prime_of_valid (c := cert_79627) (by decide)
theorem prime_79631 : Nat.Prime 79631 := prime_of_valid (c := cert_79631) (by decide)
theorem prime_79633 : Nat.Prime 79633 := prime_of_valid (c := cert_79633) (by decide)
theorem prime_79657 : Nat.Prime 79657 := prime_of_valid (c := cert_79657) (by decide)
theorem prime_79669 : Nat.Prime 79669 := prime_of_valid (c := cert_79669) (by decide)
theorem prime_79687 : Nat.Prime 79687 := prime_of_valid (c := cert_79687) (by decide)
theorem prime_79691 : Nat.Prime 79691 := prime_of_valid (c := cert_79691) (by decide)
theorem prime_79693 : Nat.Prime 79693 := prime_of_valid (c := cert_79693) (by decide)
theorem prime_79757 : Nat.Prime 79757 := prime_of_valid (c := cert_79757) (by decide)
theorem prime_79769 : Nat.Prime 79769 := prime_of_valid (c := cert_79769) (by decide)
theorem prime_79801 : Nat.Prime 79801 := prime_of_valid (c := cert_79801) (by decide)
theorem prime_79811 : Nat.Prime 79811 := prime_of_valid (c := cert_79811) (by decide)
theorem prime_79813 : Nat.Prime 79813 := prime_of_valid (c := cert_79813) (by decide)
theorem prime_79817 : Nat.Prime 79817 := prime_of_valid (c := cert_79817) (by decide)
theorem prime_79823 : Nat.Prime 79823 := prime_of_valid (c := cert_79823) (by decide)
theorem prime_79829 : Nat.Prime 79829 := prime_of_valid (c := cert_79829) (by decide)
theorem prime_79841 : Nat.Prime 79841 := prime_of_valid (c := cert_79841) (by decide)
theorem prime_79843 : Nat.Prime 79843 := prime_of_valid (c := cert_79843) (by decide)
theorem prime_79861 : Nat.Prime 79861 := prime_of_valid (c := cert_79861) (by decide)
theorem prime_79867 : Nat.Prime 79867 := prime_of_valid (c := cert_79867) (by decide)
theorem prime_79873 : Nat.Prime 79873 := prime_of_valid (c := cert_79873) (by decide)
theorem prime_79889 : Nat.Prime 79889 := prime_of_valid (c := cert_79889) (by decide)
theorem prime_79901 : Nat.Prime 79901 := prime_of_valid (c := cert_79901) (by decide)
theorem prime_79903 : Nat.Prime 79903 := prime_of_valid (c := cert_79903) (by decide)
theorem prime_79907 : Nat.Prime 79907 := prime_of_valid (c := cert_79907) (by decide)
theorem prime_79939 : Nat.Prime 79939 := prime_of_valid (c := cert_79939) (by decide)
theorem prime_79943 : Nat.Prime 79943 := prime_of_valid (c := cert_79943) (by decide)
theorem prime_79967 : Nat.Prime 79967 := prime_of_valid (c := cert_79967) (by decide)
theorem prime_79973 : Nat.Prime 79973 := prime_of_valid (c := cert_79973) (by decide)
theorem prime_79979 : Nat.Prime 79979 := prime_of_valid (c := cert_79979) (by decide)
theorem prime_79997 : Nat.Prime 79997 := prime_of_valid (c := cert_79997) (by decide)
theorem prime_79999 : Nat.Prime 79999 := prime_of_valid (c := cert_79999) (by decide)
theorem prime_80039 : Nat.Prime 80039 := prime_of_valid (c := cert_80039) (by decide)
theorem prime_80051 : Nat.Prime 80051 := prime_of_valid (c := cert_80051) (by decide)
theorem prime_80071 : Nat.Prime 80071 := prime_of_valid (c := cert_80071) (by decide)
theorem prime_80077 : Nat.Prime 80077 := prime_of_valid (c := cert_80077) (by decide)
theorem prime_80107 : Nat.Prime 80107 := prime_of_valid (c := cert_80107) (by decide)
theorem prime_80111 : Nat.Prime 80111 := prime_of_valid (c := cert_80111) (by decide)
theorem prime_80149 : Nat.Prime 80149 := prime_of_valid (c := cert_80149) (by decide)
theorem prime_80167 : Nat.Prime 80167 := prime_of_valid (c := cert_80167) (by decide)
theorem prime_80173 : Nat.Prime 80173 := prime_of_valid (c := cert_80173) (by decide)
theorem prime_80191 : Nat.Prime 80191 := prime_of_valid (c := cert_80191) (by decide)
theorem prime_80207 : Nat.Prime 80207 := prime_of_valid (c := cert_80207) (by decide)
theorem prime_80221 : Nat.Prime 80221 := prime_of_valid (c := cert_80221) (by decide)
theorem prime_80231 : Nat.Prime 80231 := prime_of_valid (c := cert_80231) (by decide)
theorem prime_80239 : Nat.Prime 80239 := prime_of_valid (c := cert_80239) (by decide)
theorem prime_80263 : Nat.Prime 80263 := prime_of_valid (c := cert_80263) (by decide)
theorem prime_80273 : Nat.Prime 80273 := prime_of_valid (c := cert_80273) (by decide)
theorem prime_80279 : Nat.Prime 80279 := prime_of_valid (c := cert_80279) (by decide)
theorem prime_80287 : Nat.Prime 80287 := prime_of_valid (c := cert_80287) (by decide)
theorem prime_80309 : Nat.Prime 80309 := prime_of_valid (c := cert_80309) (by decide)
theorem prime_80317 : Nat.Prime 80317 := prime_of_valid (c := cert_80317) (by decide)
theorem prime_80329 : Nat.Prime 80329 := prime_of_valid (c := cert_80329) (by decide)
theorem prime_80341 : Nat.Prime 80341 := prime_of_valid (c := cert_80341) (by decide)
theorem prime_80347 : Nat.Prime 80347 := prime_of_valid (c := cert_80347) (by decide)
theorem prime_80363 : Nat.Prime 80363 := prime_of_valid (c := cert_80363) (by decide)
theorem prime_80369 : Nat.Prime 80369 := prime_of_valid (c := cert_80369) (by decide)
theorem prime_80387 : Nat.Prime 80387 := prime_of_valid (c := cert_80387) (by decide)
theorem prime_80407 : Nat.Prime 80407 := prime_of_valid (c := cert_80407) (by decide)
theorem prime_80429 : Nat.Prime 80429 := prime_of_valid (c := cert_80429) (by decide)
theorem prime_80447 : Nat.Prime 80447 := prime_of_valid (c := cert_80447) (by decide)
theorem prime_80471 : Nat.Prime 80471 := prime_of_valid (c := cert_80471) (by decide)
theorem prime_80473 : Nat.Prime 80473 := prime_of_valid (c := cert_80473) (by decide)
theorem prime_80489 : Nat.Prime 80489 := prime_of_valid (c := cert_80489) (by decide)
theorem prime_80491 : Nat.Prime 80491 := prime_of_valid (c := cert_80491) (by decide)
theorem prime_80513 : Nat.Prime 80513 := prime_of_valid (c := cert_80513) (by decide)
theorem prime_80527 : Nat.Prime 80527 := prime_of_valid (c := cert_80527) (by decide)
theorem prime_80537 : Nat.Prime 80537 := prime_of_valid (c := cert_80537) (by decide)
theorem prime_80557 : Nat.Prime 80557 := prime_of_valid (c := cert_80557) (by decide)
theorem prime_80567 : Nat.Prime 80567 := prime_of_valid (c := cert_80567) (by decide)
theorem prime_80599 : Nat.Prime 80599 := prime_of_valid (c := cert_80599) (by decide)
theorem prime_80603 : Nat.Prime 80603 := prime_of_valid (c := cert_80603) (by decide)
theorem prime_80611 : Nat.Prime 80611 := prime_of_valid (c := cert_80611) (by decide)
theorem prime_80621 : Nat.Prime 80621 := prime_of_valid (c := cert_80621) (by decide)
theorem prime_80627 : Nat.Prime 80627 := prime_of_valid (c := cert_80627) (by decide)
theorem prime_80629 : Nat.Prime 80629 := prime_of_valid (c := cert_80629) (by decide)
theorem prime_80651 : Nat.Prime 80651 := prime_of_valid (c := cert_80651) (by decide)
theorem prime_80657 : Nat.Prime 80657 := prime_of_valid (c := cert_80657) (by decide)
theorem prime_80669 : Nat.Prime 80669 := prime_of_valid (c := cert_80669) (by decide)
theorem prime_80671 : Nat.Prime 80671 := prime_of_valid (c := cert_80671) (by decide)
theorem prime_80677 : Nat.Prime 80677 := prime_of_valid (c := cert_80677) (by decide)
theorem prime_80681 : Nat.Prime 80681 := prime_of_valid (c := cert_80681) (by decide)
theorem prime_80683 : Nat.Prime 80683 := prime_of_valid (c := cert_80683) (by decide)
theorem prime_80687 : Nat.Prime 80687 := prime_of_valid (c := cert_80687) (by decide)
theorem prime_80701 : Nat.Prime 80701 := prime_of_valid (c := cert_80701) (by decide)
theorem prime_80713 : Nat.Prime 80713 := prime_of_valid (c := cert_80713) (by decide)
theorem prime_80737 : Nat.Prime 80737 := prime_of_valid (c := cert_80737) (by decide)
theorem prime_80747 : Nat.Prime 80747 := prime_of_valid (c := cert_80747) (by decide)
theorem prime_80749 : Nat.Prime 80749 := prime_of_valid (c := cert_80749) (by decide)
theorem prime_80761 : Nat.Prime 80761 := prime_of_valid (c := cert_80761) (by decide)
theorem prime_80777 : Nat.Prime 80777 := prime_of_valid (c := cert_80777) (by decide)
theorem prime_80783 : Nat.Prime 80783 := prime_of_valid (c := cert_80783) (by decide)
theorem prime_80809 : Nat.Prime 80809 := prime_of_valid (c := cert_80809) (by decide)
theorem prime_80819 : Nat.Prime 80819 := prime_of_valid (c := cert_80819) (by decide)
theorem prime_80831 : Nat.Prime 80831 := prime_of_valid (c := cert_80831) (by decide)
theorem prime_80833 : Nat.Prime 80833 := prime_of_valid (c := cert_80833) (by decide)
theorem prime_80849 : Nat.Prime 80849 := prime_of_valid (c := cert_80849) (by decide)
theorem prime_80897 : Nat.Prime 80897 := prime_of_valid (c := cert_80897) (by decide)
theorem prime_80909 : Nat.Prime 80909 := prime_of_valid (c := cert_80909) (by decide)
theorem prime_80911 : Nat.Prime 80911 := prime_of_valid (c := cert_80911) (by decide)
theorem prime_80917 : Nat.Prime 80917 := prime_of_valid (c := cert_80917) (by decide)
theorem prime_80923 : Nat.Prime 80923 := prime_of_valid (c := cert_80923) (by decide)
theorem prime_80929 : Nat.Prime 80929 := prime_of_valid (c := cert_80929) (by decide)
theorem prime_80933 : Nat.Prime 80933 := prime_of_valid (c := cert_80933) (by decide)
theorem prime_80953 : Nat.Prime 80953 := prime_of_valid (c := cert_80953) (by decide)
theorem prime_80989 : Nat.Prime 80989 := prime_of_valid (c := cert_80989) (by decide)
theorem prime_81001 : Nat.Prime 81001 := prime_of_valid (c := cert_81001) (by decide)
theorem prime_81013 : Nat.Prime 81013 := prime_of_valid (c := cert_81013) (by decide)
theorem prime_81017 : Nat.Prime 81017 := prime_of_valid (c := cert_81017) (by decide)
theorem prime_81019 : Nat.Prime 81019 := prime_of_valid (c := cert_81019) (by decide)
theorem prime_81023 : Nat.Prime 81023 := prime_of_valid (c := cert_81023) (by decide)
theorem prime_81031 : Nat.Prime 81031 := prime_of_valid (c := cert_81031) (by decide)
theorem prime_81041 : Nat.Prime 81041 := prime_of_valid (c := cert_81041) (by decide)
theorem prime_81043 : Nat.Prime 81043 := prime_of_valid (c := cert_81043) (by decide)
theorem prime_81047 : Nat.Prime 81047 := prime_of_valid (c := cert_81047) (by decide)
theorem prime_81049 : Nat.Prime 81049 := prime_of_valid (c := cert_81049) (by decide)
theorem prime_81071 : Nat.Prime 81071 := prime_of_valid (c := cert_81071) (by decide)
theorem prime_81083 : Nat.Prime 81083 := prime_of_valid (c := cert_81083) (by decide)
theorem prime_81097 : Nat.Prime 81097 := prime_of_valid (c := cert_81097) (by decide)
theorem prime_81101 : Nat.Prime 81101 := prime_of_valid (c := cert_81101) (by decide)
theorem prime_81119 : Nat.Prime 81119 := prime_of_valid (c := cert_81119) (by decide)
theorem prime_81131 : Nat.Prime 81131 := prime_of_valid (c := cert_81131) (by decide)
theorem prime_81157 : Nat.Prime 81157 := prime_of_valid (c := cert_81157) (by decide)
theorem prime_81163 : Nat.Prime 81163 := prime_of_valid (c := cert_81163) (by decide)
theorem prime_81173 : Nat.Prime 81173 := prime_of_valid (c := cert_81173) (by decide)
theorem prime_81181 : Nat.Prime 81181 := prime_of_valid (c := cert_81181) (by decide)
theorem prime_81197 : Nat.Prime 81197 := prime_of_valid (c := cert_81197) (by decide)
theorem prime_81199 : Nat.Prime 81199 := prime_of_valid (c := cert_81199) (by decide)
theorem prime_81203 : Nat.Prime 81203 := prime_of_valid (c := cert_81203) (by decide)
theorem prime_81223 : Nat.Prime 81223 := prime_of_valid (c := cert_81223) (by decide)
theorem prime_81233 : Nat.Prime 81233 := prime_of_valid (c := cert_81233) (by decide)
theorem prime_81281 : Nat.Prime 81281 := prime_of_valid (c := cert_81281) (by decide)
theorem prime_81283 : Nat.Prime 81283 := prime_of_valid (c := cert_81283) (by decide)
theorem prime_81293 : Nat.Prime 81293 := prime_of_valid (c := cert_81293) (by decide)
theorem prime_81299 : Nat.Prime 81299 := prime_of_valid (c := cert_81299) (by decide)
theorem prime_81307 : Nat.Prime 81307 := prime_of_valid (c := cert_81307) (by decide)
theorem prime_81343 : Nat.Prime 81343 := prime_of_valid (c := cert_81343) (by decide)
theorem prime_81353 : Nat.Prime 81353 := prime_of_valid (c := cert_81353) (by decide)
theorem prime_81359 : Nat.Prime 81359 := prime_of_valid (c := cert_81359) (by decide)
theorem prime_81371 : Nat.Prime 81371 := prime_of_valid (c := cert_81371) (by decide)
theorem prime_81373 : Nat.Prime 81373 := prime_of_valid (c := cert_81373) (by decide)
theorem prime_81401 : Nat.Prime 81401 := prime_of_valid (c := cert_81401) (by decide)
theorem prime_81409 : Nat.Prime 81409 := prime_of_valid (c := cert_81409) (by decide)
theorem prime_81421 : Nat.Prime 81421 := prime_of_valid (c := cert_81421) (by decide)
theorem prime_81439 : Nat.Prime 81439 := prime_of_valid (c := cert_81439) (by decide)
theorem prime_81457 : Nat.Prime 81457 := prime_of_valid (c := cert_81457) (by decide)
theorem prime_81463 : Nat.Prime 81463 := prime_of_valid (c := cert_81463) (by decide)
theorem prime_81509 : Nat.Prime 81509 := prime_of_valid (c := cert_81509) (by decide)
theorem prime_81517 : Nat.Prime 81517 := prime_of_valid (c := cert_81517) (by decide)
theorem prime_81527 : Nat.Prime 81527 := prime_of_valid (c := cert_81527) (by decide)
theorem prime_81533 : Nat.Prime 81533 := prime_of_valid (c := cert_81533) (by decide)
theorem prime_81547 : Nat.Prime 81547 := prime_of_valid (c := cert_81547) (by decide)
theorem prime_81551 : Nat.Prime 81551 := prime_of_valid (c := cert_81551) (by decide)
theorem prime_81553 : Nat.Prime 81553 := prime_of_valid (c := cert_81553) (by decide)
theorem prime_81559 : Nat.Prime 81559 := prime_of_valid (c := cert_81559) (by decide)
theorem prime_81563 : Nat.Prime 81563 := prime_of_valid (c := cert_81563) (by decide)
theorem prime_81611 : Nat.Prime 81611 := prime_of_valid (c := cert_81611) (by decide)
theorem prime_81619 : Nat.Prime 81619 := prime_of_valid (c := cert_81619) (by decide)
theorem prime_81629 : Nat.Prime 81629 := prime_of_valid (c := cert_81629) (by decide)
theorem prime_81637 : Nat.Prime 81637 := prime_of_valid (c := cert_81637) (by decide)
theorem prime_81649 : Nat.Prime 81649 := prime_of_valid (c := cert_81649) (by decide)
theorem prime_81667 : Nat.Prime 81667 := prime_of_valid (c := cert_81667) (by decide)
theorem prime_81689 : Nat.Prime 81689 := prime_of_valid (c := cert_81689) (by decide)
theorem prime_81703 : Nat.Prime 81703 := prime_of_valid (c := cert_81703) (by decide)
theorem prime_81707 : Nat.Prime 81707 := prime_of_valid (c := cert_81707) (by decide)
theorem prime_81727 : Nat.Prime 81727 := prime_of_valid (c := cert_81727) (by decide)
theorem prime_81749 : Nat.Prime 81749 := prime_of_valid (c := cert_81749) (by decide)
theorem prime_81761 : Nat.Prime 81761 := prime_of_valid (c := cert_81761) (by decide)
theorem prime_81799 : Nat.Prime 81799 := prime_of_valid (c := cert_81799) (by decide)
theorem prime_81817 : Nat.Prime 81817 := prime_of_valid (c := cert_81817) (by decide)
theorem prime_81839 : Nat.Prime 81839 := prime_of_valid (c := cert_81839) (by decide)
theorem prime_81847 : Nat.Prime 81847 := prime_of_valid (c := cert_81847) (by decide)
theorem prime_81899 : Nat.Prime 81899 := prime_of_valid (c := cert_81899) (by decide)
theorem prime_81901 : Nat.Prime 81901 := prime_of_valid (c := cert_81901) (by decide)
theorem prime_81929 : Nat.Prime 81929 := prime_of_valid (c := cert_81929) (by decide)
theorem prime_81931 : Nat.Prime 81931 := prime_of_valid (c := cert_81931) (by decide)
theorem prime_81937 : Nat.Prime 81937 := prime_of_valid (c := cert_81937) (by decide)
theorem prime_81943 : Nat.Prime 81943 := prime_of_valid (c := cert_81943) (by decide)
theorem prime_81953 : Nat.Prime 81953 := prime_of_valid (c := cert_81953) (by decide)
theorem prime_81967 : Nat.Prime 81967 := prime_of_valid (c := cert_81967) (by decide)
theorem prime_81971 : Nat.Prime 81971 := prime_of_valid (c := cert_81971) (by decide)
theorem prime_81973 : Nat.Prime 81973 := prime_of_valid (c := cert_81973) (by decide)
theorem prime_82003 : Nat.Prime 82003 := prime_of_valid (c := cert_82003) (by decide)
theorem prime_82007 : Nat.Prime 82007 := prime_of_valid (c := cert_82007) (by decide)
theorem prime_82009 : Nat.Prime 82009 := prime_of_valid (c := cert_82009) (by decide)
theorem prime_82013 : Nat.Prime 82013 := prime_of_valid (c := cert_82013) (by decide)
theorem prime_82037 : Nat.Prime 82037 := prime_of_valid (c := cert_82037) (by decide)
theorem prime_82067 : Nat.Prime 82067 := prime_of_valid (c := cert_82067) (by decide)
theorem prime_82073 : Nat.Prime 82073 := prime_of_valid (c := cert_82073) (by decide)
theorem prime_82129 : Nat.Prime 82129 := prime_of_valid (c := cert_82129) (by decide)
theorem prime_82139 : Nat.Prime 82139 := prime_of_valid (c := cert_82139) (by decide)
theorem prime_82141 : Nat.Prime 82141 := prime_of_valid (c := cert_82141) (by decide)
theorem prime_82163 : Nat.Prime 82163 := prime_of_valid (c := cert_82163) (by decide)
theorem prime_82171 : Nat.Prime 82171 := prime_of_valid (c := cert_82171) (by decide)
theorem prime_82183 : Nat.Prime 82183 := prime_of_valid (c := cert_82183) (by decide)
theorem prime_82189 : Nat.Prime 82189 := prime_of_valid (c := cert_82189) (by decide)
theorem prime_82193 : Nat.Prime 82193 := prime_of_valid (c := cert_82193) (by decide)
theorem prime_82207 : Nat.Prime 82207 := prime_of_valid (c := cert_82207) (by decide)
theorem prime_82217 : Nat.Prime 82217 := prime_of_valid (c := cert_82217) (by decide)
theorem prime_82219 : Nat.Prime 82219 := prime_of_valid (c := cert_82219) (by decide)
theorem prime_82223 : Nat.Prime 82223 := prime_of_valid (c := cert_82223) (by decide)
theorem prime_82231 : Nat.Prime 82231 := prime_of_valid (c := cert_82231) (by decide)
theorem prime_82241 : Nat.Prime 82241 := prime_of_valid (c := cert_82241) (by decide)
theorem prime_82261 : Nat.Prime 82261 := prime_of_valid (c := cert_82261) (by decide)
theorem prime_82267 : Nat.Prime 82267 := prime_of_valid (c := cert_82267) (by decide)
theorem prime_82279 : Nat.Prime 82279 := prime_of_valid (c := cert_82279) (by decide)
theorem prime_82339 : Nat.Prime 82339 := prime_of_valid (c := cert_82339) (by decide)
theorem prime_82349 : Nat.Prime 82349 := prime_of_valid (c := cert_82349) (by decide)
theorem prime_82351 : Nat.Prime 82351 := prime_of_valid (c := cert_82351) (by decide)
theorem prime_82373 : Nat.Prime 82373 := prime_of_valid (c := cert_82373) (by decide)
theorem prime_82421 : Nat.Prime 82421 := prime_of_valid (c := cert_82421) (by decide)
theorem prime_82457 : Nat.Prime 82457 := prime_of_valid (c := cert_82457) (by decide)
theorem prime_82463 : Nat.Prime 82463 := prime_of_valid (c := cert_82463) (by decide)
theorem prime_82469 : Nat.Prime 82469 := prime_of_valid (c := cert_82469) (by decide)
theorem prime_82471 : Nat.Prime 82471 := prime_of_valid (c := cert_82471) (by decide)
theorem prime_82483 : Nat.Prime 82483 := prime_of_valid (c := cert_82483) (by decide)
theorem prime_82487 : Nat.Prime 82487 := prime_of_valid (c := cert_82487) (by decide)
theorem prime_82493 : Nat.Prime 82493 := prime_of_valid (c := cert_82493) (by decide)
theorem prime_82499 : Nat.Prime 82499 := prime_of_valid (c := cert_82499) (by decide)
theorem prime_82507 : Nat.Prime 82507 := prime_of_valid (c := cert_82507) (by decide)
theorem prime_82529 : Nat.Prime 82529 := prime_of_valid (c := cert_82529) (by decide)
theorem prime_82531 : Nat.Prime 82531 := prime_of_valid (c := cert_82531) (by decide)
theorem prime_82549 : Nat.Prime 82549 := prime_of_valid (c := cert_82549) (by decide)
theorem prime_82561 : Nat.Prime 82561 := prime_of_valid (c := cert_82561) (by decide)
theorem prime_82567 : Nat.Prime 82567 := prime_of_valid (c := cert_82567) (by decide)
theorem prime_82571 : Nat.Prime 82571 := prime_of_valid (c := cert_82571) (by decide)
theorem prime_82601 : Nat.Prime 82601 := prime_of_valid (c := cert_82601) (by decide)
theorem prime_82609 : Nat.Prime 82609 := prime_of_valid (c := cert_82609) (by decide)
theorem prime_82619 : Nat.Prime 82619 := prime_of_valid (c := cert_82619) (by decide)
theorem prime_82633 : Nat.Prime 82633 := prime_of_valid (c := cert_82633) (by decide)
theorem prime_82651 : Nat.Prime 82651 := prime_of_valid (c := cert_82651) (by decide)
theorem prime_82657 : Nat.Prime 82657 := prime_of_valid (c := cert_82657) (by decide)
theorem prime_82699 : Nat.Prime 82699 := prime_of_valid (c := cert_82699) (by decide)
theorem prime_82721 : Nat.Prime 82721 := prime_of_valid (c := cert_82721) (by decide)
theorem prime_82723 : Nat.Prime 82723 := prime_of_valid (c := cert_82723) (by decide)
theorem prime_82729 : Nat.Prime 82729 := prime_of_valid (c := cert_82729) (by decide)
theorem prime_82757 : Nat.Prime 82757 := prime_of_valid (c := cert_82757) (by decide)
theorem prime_82759 : Nat.Prime 82759 := prime_of_valid (c := cert_82759) (by decide)
theorem prime_82763 : Nat.Prime 82763 := prime_of_valid (c := cert_82763) (by decide)
theorem prime_82781 : Nat.Prime 82781 := prime_of_valid (c := cert_82781) (by decide)
theorem prime_82793 : Nat.Prime 82793 := prime_of_valid (c := cert_82793) (by decide)
theorem prime_82799 : Nat.Prime 82799 := prime_of_valid (c := cert_82799) (by decide)
theorem prime_82813 : Nat.Prime 82813 := prime_of_valid (c := cert_82813) (by decide)
theorem prime_82837 : Nat.Prime 82837 := prime_of_valid (c := cert_82837) (by decide)
theorem prime_82883 : Nat.Prime 82883 := prime_of_valid (c := cert_82883) (by decide)
theorem prime_82889 : Nat.Prime 82889 := prime_of_valid (c := cert_82889) (by decide)
theorem prime_82903 : Nat.Prime 82903 := prime_of_valid (c := cert_82903) (by decide)
theorem prime_82913 : Nat.Prime 82913 := prime_of_valid (c := cert_82913) (by decide)
theorem prime_82963 : Nat.Prime 82963 := prime_of_valid (c := cert_82963) (by decide)
theorem prime_82981 : Nat.Prime 82981 := prime_of_valid (c := cert_82981) (by decide)
theorem prime_82997 : Nat.Prime 82997 := prime_of_valid (c := cert_82997) (by decide)
theorem prime_83003 : Nat.Prime 83003 := prime_of_valid (c := cert_83003) (by decide)
theorem prime_83009 : Nat.Prime 83009 := prime_of_valid (c := cert_83009) (by decide)
theorem prime_83047 : Nat.Prime 83047 := prime_of_valid (c := cert_83047) (by decide)
theorem prime_83059 : Nat.Prime 83059 := prime_of_valid (c := cert_83059) (by decide)
theorem prime_83063 : Nat.Prime 83063 := prime_of_valid (c := cert_83063) (by decide)
theorem prime_83071 : Nat.Prime 83071 := prime_of_valid (c := cert_83071) (by decide)
theorem prime_83077 : Nat.Prime 83077 := prime_of_valid (c := cert_83077) (by decide)
theorem prime_83089 : Nat.Prime 83089 := prime_of_valid (c := cert_83089) (by decide)
theorem prime_83101 : Nat.Prime 83101 := prime_of_valid (c := cert_83101) (by decide)
theorem prime_83117 : Nat.Prime 83117 := prime_of_valid (c := cert_83117) (by decide)
theorem prime_83137 : Nat.Prime 83137 := prime_of_valid (c := cert_83137) (by decide)
theorem prime_83177 : Nat.Prime 83177 := prime_of_valid (c := cert_83177) (by decide)
theorem prime_83203 : Nat.Prime 83203 := prime_of_valid (c := cert_83203) (by decide)
theorem prime_83207 : Nat.Prime 83207 := prime_of_valid (c := cert_83207) (by decide)
theorem prime_83219 : Nat.Prime 83219 := prime_of_valid (c := cert_83219) (by decide)
theorem prime_83221 : Nat.Prime 83221 := prime_of_valid (c := cert_83221) (by decide)
theorem prime_83227 : Nat.Prime 83227 := prime_of_valid (c := cert_83227) (by decide)
theorem prime_83233 : Nat.Prime 83233 := prime_of_valid (c := cert_83233) (by decide)
theorem prime_83243 : Nat.Prime 83243 := prime_of_valid (c := cert_83243) (by decide)
theorem prime_83257 : Nat.Prime 83257 := prime_of_valid (c := cert_83257) (by decide)
theorem prime_83267 : Nat.Prime 83267 := prime_of_valid (c := cert_83267) (by decide)
theorem prime_83273 : Nat.Prime 83273 := prime_of_valid (c := cert_83273) (by decide)
theorem prime_83299 : Nat.Prime 83299 := prime_of_valid (c := cert_83299) (by decide)
theorem prime_83311 : Nat.Prime 83311 := prime_of_valid (c := cert_83311) (by decide)
theorem prime_83357 : Nat.Prime 83357 := prime_of_valid (c := cert_83357) (by decide)
theorem prime_83383 : Nat.Prime 83383 := prime_of_valid (c := cert_83383) (by decide)
theorem prime_83389 : Nat.Prime 83389 := prime_of_valid (c := cert_83389) (by decide)
theorem prime_83399 : Nat.Prime 83399 := prime_of_valid (c := cert_83399) (by decide)
theorem prime_83401 : Nat.Prime 83401 := prime_of_valid (c := cert_83401) (by decide)
theorem prime_83407 : Nat.Prime 83407 := prime_of_valid (c := cert_83407) (by decide)
theorem prime_83417 : Nat.Prime 83417 := prime_of_valid (c := cert_83417) (by decide)
theorem prime_83431 : Nat.Prime 83431 := prime_of_valid (c := cert_83431) (by decide)
theorem prime_83437 : Nat.Prime 83437 := prime_of_valid (c := cert_83437) (by decide)
theorem prime_83449 : Nat.Prime 83449 := prime_of_valid (c := cert_83449) (by decide)
theorem prime_83459 : Nat.Prime 83459 := prime_of_valid (c := cert_83459) (by decide)
theorem prime_83471 : Nat.Prime 83471 := prime_of_valid (c := cert_83471) (by decide)
theorem prime_83477 : Nat.Prime 83477 := prime_of_valid (c := cert_83477) (by decide)
theorem prime_83497 : Nat.Prime 83497 := prime_of_valid (c := cert_83497) (by decide)
theorem prime_83561 : Nat.Prime 83561 := prime_of_valid (c := cert_83561) (by decide)
theorem prime_83563 : Nat.Prime 83563 := prime_of_valid (c := cert_83563) (by decide)
theorem prime_83579 : Nat.Prime 83579 := prime_of_valid (c := cert_83579) (by decide)
theorem prime_83591 : Nat.Prime 83591 := prime_of_valid (c := cert_83591) (by decide)
theorem prime_83597 : Nat.Prime 83597 := prime_of_valid (c := cert_83597) (by decide)
theorem prime_83609 : Nat.Prime 83609 := prime_of_valid (c := cert_83609) (by decide)
theorem prime_83617 : Nat.Prime 83617 := prime_of_valid (c := cert_83617) (by decide)
theorem prime_83621 : Nat.Prime 83621 := prime_of_valid (c := cert_83621) (by decide)
theorem prime_83639 : Nat.Prime 83639 := prime_of_valid (c := cert_83639) (by decide)
theorem prime_83641 : Nat.Prime 83641 := prime_of_valid (c := cert_83641) (by decide)
theorem prime_83653 : Nat.Prime 83653 := prime_of_valid (c := cert_83653) (by decide)
theorem prime_83663 : Nat.Prime 83663 := prime_of_valid (c := cert_83663) (by decide)
theorem prime_83689 : Nat.Prime 83689 := prime_of_valid (c := cert_83689) (by decide)
theorem prime_83701 : Nat.Prime 83701 := prime_of_valid (c := cert_83701) (by decide)
theorem prime_83717 : Nat.Prime 83717 := prime_of_valid (c := cert_83717) (by decide)
theorem prime_83719 : Nat.Prime 83719 := prime_of_valid (c := cert_83719) (by decide)
theorem prime_83761 : Nat.Prime 83761 := prime_of_valid (c := cert_83761) (by decide)
theorem prime_83773 : Nat.Prime 83773 := prime_of_valid (c := cert_83773) (by decide)
theorem prime_83777 : Nat.Prime 83777 := prime_of_valid (c := cert_83777) (by decide)
theorem prime_83813 : Nat.Prime 83813 := prime_of_valid (c := cert_83813) (by decide)
theorem prime_83833 : Nat.Prime 83833 := prime_of_valid (c := cert_83833) (by decide)
theorem prime_83843 : Nat.Prime 83843 := prime_of_valid (c := cert_83843) (by decide)
theorem prime_83857 : Nat.Prime 83857 := prime_of_valid (c := cert_83857) (by decide)
theorem prime_83869 : Nat.Prime 83869 := prime_of_valid (c := cert_83869) (by decide)
theorem prime_83873 : Nat.Prime 83873 := prime_of_valid (c := cert_83873) (by decide)
theorem prime_83891 : Nat.Prime 83891 := prime_of_valid (c := cert_83891) (by decide)
theorem prime_83911 : Nat.Prime 83911 := prime_of_valid (c := cert_83911) (by decide)
theorem prime_83921 : Nat.Prime 83921 := prime_of_valid (c := cert_83921) (by decide)
theorem prime_83933 : Nat.Prime 83933 := prime_of_valid (c := cert_83933) (by decide)
theorem prime_83939 : Nat.Prime 83939 := prime_of_valid (c := cert_83939) (by decide)
theorem prime_83969 : Nat.Prime 83969 := prime_of_valid (c := cert_83969) (by decide)
theorem prime_83983 : Nat.Prime 83983 := prime_of_valid (c := cert_83983) (by decide)
theorem prime_83987 : Nat.Prime 83987 := prime_of_valid (c := cert_83987) (by decide)
theorem prime_84011 : Nat.Prime 84011 := prime_of_valid (c := cert_84011) (by decide)
theorem prime_84017 : Nat.Prime 84017 := prime_of_valid (c := cert_84017) (by decide)
theorem prime_84047 : Nat.Prime 84047 := prime_of_valid (c := cert_84047) (by decide)
theorem prime_84059 : Nat.Prime 84059 := prime_of_valid (c := cert_84059) (by decide)
theorem prime_84061 : Nat.Prime 84061 := prime_of_valid (c := cert_84061) (by decide)
theorem prime_84089 : Nat.Prime 84089 := prime_of_valid (c := cert_84089) (by decide)
theorem prime_84121 : Nat.Prime 84121 := prime_of_valid (c := cert_84121) (by decide)
theorem prime_84131 : Nat.Prime 84131 := prime_of_valid (c := cert_84131) (by decide)
theorem prime_84137 : Nat.Prime 84137 := prime_of_valid (c := cert_84137) (by decide)
theorem prime_84163 : Nat.Prime 84163 := prime_of_valid (c := cert_84163) (by decide)
theorem prime_84179 : Nat.Prime 84179 := prime_of_valid (c := cert_84179) (by decide)
theorem prime_84191 : Nat.Prime 84191 := prime_of_valid (c := cert_84191) (by decide)
theorem prime_84211 : Nat.Prime 84211 := prime_of_valid (c := cert_84211) (by decide)
theorem prime_84221 : Nat.Prime 84221 := prime_of_valid (c := cert_84221) (by decide)
theorem prime_84223 : Nat.Prime 84223 := prime_of_valid (c := cert_84223) (by decide)
theorem prime_84229 : Nat.Prime 84229 := prime_of_valid (c := cert_84229) (by decide)
theorem prime_84247 : Nat.Prime 84247 := prime_of_valid (c := cert_84247) (by decide)
theorem prime_84263 : Nat.Prime 84263 := prime_of_valid (c := cert_84263) (by decide)
theorem prime_84299 : Nat.Prime 84299 := prime_of_valid (c := cert_84299) (by decide)
theorem prime_84313 : Nat.Prime 84313 := prime_of_valid (c := cert_84313) (by decide)
theorem prime_84317 : Nat.Prime 84317 := prime_of_valid (c := cert_84317) (by decide)
theorem prime_84319 : Nat.Prime 84319 := prime_of_valid (c := cert_84319) (by decide)
theorem prime_84347 : Nat.Prime 84347 := prime_of_valid (c := cert_84347) (by decide)
theorem prime_84349 : Nat.Prime 84349 := prime_of_valid (c := cert_84349) (by decide)
theorem prime_84377 : Nat.Prime 84377 := prime_of_valid (c := cert_84377) (by decide)
theorem prime_84389 : Nat.Prime 84389 := prime_of_valid (c := cert_84389) (by decide)
theorem prime_84391 : Nat.Prime 84391 := prime_of_valid (c := cert_84391) (by decide)
theorem prime_84401 : Nat.Prime 84401 := prime_of_valid (c := cert_84401) (by decide)
theorem prime_84407 : Nat.Prime 84407 := prime_of_valid (c := cert_84407) (by decide)
theorem prime_84421 : Nat.Prime 84421 := prime_of_valid (c := cert_84421) (by decide)
theorem prime_84431 : Nat.Prime 84431 := prime_of_valid (c := cert_84431) (by decide)
theorem prime_84437 : Nat.Prime 84437 := prime_of_valid (c := cert_84437) (by decide)
theorem prime_84443 : Nat.Prime 84443 := prime_of_valid (c := cert_84443) (by decide)
theorem prime_84449 : Nat.Prime 84449 := prime_of_valid (c := cert_84449) (by decide)
theorem prime_84457 : Nat.Prime 84457 := prime_of_valid (c := cert_84457) (by decide)
theorem prime_84463 : Nat.Prime 84463 := prime_of_valid (c := cert_84463) (by decide)
theorem prime_84467 : Nat.Prime 84467 := prime_of_valid (c := cert_84467) (by decide)
theorem prime_84481 : Nat.Prime 84481 := prime_of_valid (c := cert_84481) (by decide)
theorem prime_84499 : Nat.Prime 84499 := prime_of_valid (c := cert_84499) (by decide)
theorem prime_84503 : Nat.Prime 84503 := prime_of_valid (c := cert_84503) (by decide)
theorem prime_84509 : Nat.Prime 84509 := prime_of_valid (c := cert_84509) (by decide)
theorem prime_84523 : Nat.Prime 84523 := prime_of_valid (c := cert_84523) (by decide)
theorem prime_84533 : Nat.Prime 84533 := prime_of_valid (c := cert_84533) (by decide)
theorem prime_84551 : Nat.Prime 84551 := prime_of_valid (c := cert_84551) (by decide)
theorem prime_84559 : Nat.Prime 84559 := prime_of_valid (c := cert_84559) (by decide)
theorem prime_84589 : Nat.Prime 84589 := prime_of_valid (c := cert_84589) (by decide)
theorem prime_84629 : Nat.Prime 84629 := prime_of_valid (c := cert_84629) (by decide)
theorem prime_84649 : Nat.Prime 84649 := prime_of_valid (c := cert_84649) (by decide)
theorem prime_84653 : Nat.Prime 84653 := prime_of_valid (c := cert_84653) (by decide)
theorem prime_84659 : Nat.Prime 84659 := prime_of_valid (c := cert_84659) (by decide)
theorem prime_84673 : Nat.Prime 84673 := prime_of_valid (c := cert_84673) (by decide)
theorem prime_84691 : Nat.Prime 84691 := prime_of_valid (c := cert_84691) (by decide)
theorem prime_84697 : Nat.Prime 84697 := prime_of_valid (c := cert_84697) (by decide)
theorem prime_84701 : Nat.Prime 84701 := prime_of_valid (c := cert_84701) (by decide)
theorem prime_84719 : Nat.Prime 84719 := prime_of_valid (c := cert_84719) (by decide)
theorem prime_84731 : Nat.Prime 84731 := prime_of_valid (c := cert_84731) (by decide)
theorem prime_84737 : Nat.Prime 84737 := prime_of_valid (c := cert_84737) (by decide)
theorem prime_84751 : Nat.Prime 84751 := prime_of_valid (c := cert_84751) (by decide)
theorem prime_84761 : Nat.Prime 84761 := prime_of_valid (c := cert_84761) (by decide)
theorem prime_84787 : Nat.Prime 84787 := prime_of_valid (c := cert_84787) (by decide)
theorem prime_84793 : Nat.Prime 84793 := prime_of_valid (c := cert_84793) (by decide)
theorem prime_84809 : Nat.Prime 84809 := prime_of_valid (c := cert_84809) (by decide)
theorem prime_84811 : Nat.Prime 84811 := prime_of_valid (c := cert_84811) (by decide)
theorem prime_84827 : Nat.Prime 84827 := prime_of_valid (c := cert_84827) (by decide)
theorem prime_84857 : Nat.Prime 84857 := prime_of_valid (c := cert_84857) (by decide)
theorem prime_84859 : Nat.Prime 84859 := prime_of_valid (c := cert_84859) (by decide)
theorem prime_84869 : Nat.Prime 84869 := prime_of_valid (c := cert_84869) (by decide)
theorem prime_84871 : Nat.Prime 84871 := prime_of_valid (c := cert_84871) (by decide)
theorem prime_84913 : Nat.Prime 84913 := prime_of_valid (c := cert_84913) (by decide)
theorem prime_84961 : Nat.Prime 84961 := prime_of_valid (c := cert_84961) (by decide)
theorem prime_84967 : Nat.Prime 84967 := prime_of_valid (c := cert_84967) (by decide)
theorem prime_84977 : Nat.Prime 84977 := prime_of_valid (c := cert_84977) (by decide)
theorem prime_84979 : Nat.Prime 84979 := prime_of_valid (c := cert_84979) (by decide)
theorem prime_84991 : Nat.Prime 84991 := prime_of_valid (c := cert_84991) (by decide)
theorem prime_85009 : Nat.Prime 85009 := prime_of_valid (c := cert_85009) (by decide)
theorem prime_85027 : Nat.Prime 85027 := prime_of_valid (c := cert_85027) (by decide)
theorem prime_85037 : Nat.Prime 85037 := prime_of_valid (c := cert_85037) (by decide)
theorem prime_85049 : Nat.Prime 85049 := prime_of_valid (c := cert_85049) (by decide)
theorem prime_85061 : Nat.Prime 85061 := prime_of_valid (c := cert_85061) (by decide)
theorem prime_85081 : Nat.Prime 85081 := prime_of_valid (c := cert_85081) (by decide)
theorem prime_85087 : Nat.Prime 85087 := prime_of_valid (c := cert_85087) (by decide)
theorem prime_85091 : Nat.Prime 85091 := prime_of_valid (c := cert_85091) (by decide)
theorem prime_85093 : Nat.Prime 85093 := prime_of_valid (c := cert_85093) (by decide)
theorem prime_85103 : Nat.Prime 85103 := prime_of_valid (c := cert_85103) (by decide)
theorem prime_85109 : Nat.Prime 85109 := prime_of_valid (c := cert_85109) (by decide)
theorem prime_85133 : Nat.Prime 85133 := prime_of_valid (c := cert_85133) (by decide)
theorem prime_85147 : Nat.Prime 85147 := prime_of_valid (c := cert_85147) (by decide)
theorem prime_85159 : Nat.Prime 85159 := prime_of_valid (c := cert_85159) (by decide)
theorem prime_85199 : Nat.Prime 85199 := prime_of_valid (c := cert_85199) (by decide)
theorem prime_85201 : Nat.Prime 85201 := prime_of_valid (c := cert_85201) (by decide)
theorem prime_85213 : Nat.Prime 85213 := prime_of_valid (c := cert_85213) (by decide)
theorem prime_85223 : Nat.Prime 85223 := prime_of_valid (c := cert_85223) (by decide)
theorem prime_85297 : Nat.Prime 85297 := prime_of_valid (c := cert_85297) (by decide)
theorem prime_85303 : Nat.Prime 85303 := prime_of_valid (c := cert_85303) (by decide)
theorem prime_85313 : Nat.Prime 85313 := prime_of_valid (c := cert_85313) (by decide)
theorem prime_85331 : Nat.Prime 85331 := prime_of_valid (c := cert_85331) (by decide)
theorem prime_85333 : Nat.Prime 85333 := prime_of_valid (c := cert_85333) (by decide)
theorem prime_85361 : Nat.Prime 85361 := prime_of_valid (c := cert_85361) (by decide)
theorem prime_85363 : Nat.Prime 85363 := prime_of_valid (c := cert_85363) (by decide)
theorem prime_85369 : Nat.Prime 85369 := prime_of_valid (c := cert_85369) (by decide)
theorem prime_85381 : Nat.Prime 85381 := prime_of_valid (c := cert_85381) (by decide)
theorem prime_85411 : Nat.Prime 85411 := prime_of_valid (c := cert_85411) (by decide)
theorem prime_85427 : Nat.Prime 85427 := prime_of_valid (c := cert_85427) (by decide)
theorem prime_85429 : Nat.Prime 85429 := prime_of_valid (c := cert_85429) (by decide)
theorem prime_85439 : Nat.Prime 85439 := prime_of_valid (c := cert_85439) (by decide)
theorem prime_85453 : Nat.Prime 85453 := prime_of_valid (c := cert_85453) (by decide)
theorem prime_85487 : Nat.Prime 85487 := prime_of_valid (c := cert_85487) (by decide)
theorem prime_85513 : Nat.Prime 85513 := prime_of_valid (c := cert_85513) (by decide)
theorem prime_85517 : Nat.Prime 85517 := prime_of_valid (c := cert_85517) (by decide)
theorem prime_85523 : Nat.Prime 85523 := prime_of_valid (c := cert_85523) (by decide)
theorem prime_85531 : Nat.Prime 85531 := prime_of_valid (c := cert_85531) (by decide)
theorem prime_85549 : Nat.Prime 85549 := prime_of_valid (c := cert_85549) (by decide)
theorem prime_85571 : Nat.Prime 85571 := prime_of_valid (c := cert_85571) (by decide)
theorem prime_85577 : Nat.Prime 85577 := prime_of_valid (c := cert_85577) (by decide)
theorem prime_85597 : Nat.Prime 85597 := prime_of_valid (c := cert_85597) (by decide)
theorem prime_85601 : Nat.Prime 85601 := prime_of_valid (c := cert_85601) (by decide)
theorem prime_85607 : Nat.Prime 85607 := prime_of_valid (c := cert_85607) (by decide)
theorem prime_85621 : Nat.Prime 85621 := prime_of_valid (c := cert_85621) (by decide)
theorem prime_85627 : Nat.Prime 85627 := prime_of_valid (c := cert_85627) (by decide)
theorem prime_85639 : Nat.Prime 85639 := prime_of_valid (c := cert_85639) (by decide)
theorem prime_85667 : Nat.Prime 85667 := prime_of_valid (c := cert_85667) (by decide)
theorem prime_85669 : Nat.Prime 85669 := prime_of_valid (c := cert_85669) (by decide)
theorem prime_85691 : Nat.Prime 85691 := prime_of_valid (c := cert_85691) (by decide)
theorem prime_85703 : Nat.Prime 85703 := prime_of_valid (c := cert_85703) (by decide)
theorem prime_85717 : Nat.Prime 85717 := prime_of_valid (c := cert_85717) (by decide)
theorem prime_85733 : Nat.Prime 85733 := prime_of_valid (c := cert_85733) (by decide)
theorem prime_85751 : Nat.Prime 85751 := prime_of_valid (c := cert_85751) (by decide)
theorem prime_85781 : Nat.Prime 85781 := prime_of_valid (c := cert_85781) (by decide)
theorem prime_85793 : Nat.Prime 85793 := prime_of_valid (c := cert_85793) (by decide)
theorem prime_85817 : Nat.Prime 85817 := prime_of_valid (c := cert_85817) (by decide)
theorem prime_85819 : Nat.Prime 85819 := prime_of_valid (c := cert_85819) (by decide)
theorem prime_85829 : Nat.Prime 85829 := prime_of_valid (c := cert_85829) (by decide)
theorem prime_85831 : Nat.Prime 85831 := prime_of_valid (c := cert_85831) (by decide)
theorem prime_85837 : Nat.Prime 85837 := prime_of_valid (c := cert_85837) (by decide)
theorem prime_85843 : Nat.Prime 85843 := prime_of_valid (c := cert_85843) (by decide)
theorem prime_85847 : Nat.Prime 85847 := prime_of_valid (c := cert_85847) (by decide)
theorem prime_85853 : Nat.Prime 85853 := prime_of_valid (c := cert_85853) (by decide)
theorem prime_85889 : Nat.Prime 85889 := prime_of_valid (c := cert_85889) (by decide)
theorem prime_85903 : Nat.Prime 85903 := prime_of_valid (c := cert_85903) (by decide)
theorem prime_85909 : Nat.Prime 85909 := prime_of_valid (c := cert_85909) (by decide)
theorem prime_85933 : Nat.Prime 85933 := prime_of_valid (c := cert_85933) (by decide)
theorem prime_85991 : Nat.Prime 85991 := prime_of_valid (c := cert_85991) (by decide)
theorem prime_85999 : Nat.Prime 85999 := prime_of_valid (c := cert_85999) (by decide)
theorem prime_86011 : Nat.Prime 86011 := prime_of_valid (c := cert_86011) (by decide)
theorem prime_86027 : Nat.Prime 86027 := prime_of_valid (c := cert_86027) (by decide)
theorem prime_86029 : Nat.Prime 86029 := prime_of_valid (c := cert_86029) (by decide)
theorem prime_86069 : Nat.Prime 86069 := prime_of_valid (c := cert_86069) (by decide)
theorem prime_86083 : Nat.Prime 86083 := prime_of_valid (c := cert_86083) (by decide)
theorem prime_86111 : Nat.Prime 86111 := prime_of_valid (c := cert_86111) (by decide)
theorem prime_86113 : Nat.Prime 86113 := prime_of_valid (c := cert_86113) (by decide)
theorem prime_86117 : Nat.Prime 86117 := prime_of_valid (c := cert_86117) (by decide)
theorem prime_86131 : Nat.Prime 86131 := prime_of_valid (c := cert_86131) (by decide)
theorem prime_86143 : Nat.Prime 86143 := prime_of_valid (c := cert_86143) (by decide)
theorem prime_86171 : Nat.Prime 86171 := prime_of_valid (c := cert_86171) (by decide)
theorem prime_86179 : Nat.Prime 86179 := prime_of_valid (c := cert_86179) (by decide)
theorem prime_86183 : Nat.Prime 86183 := prime_of_valid (c := cert_86183) (by decide)
theorem prime_86197 : Nat.Prime 86197 := prime_of_valid (c := cert_86197) (by decide)
theorem prime_86239 : Nat.Prime 86239 := prime_of_valid (c := cert_86239) (by decide)
theorem prime_86243 : Nat.Prime 86243 := prime_of_valid (c := cert_86243) (by decide)
theorem prime_86249 : Nat.Prime 86249 := prime_of_valid (c := cert_86249) (by decide)
theorem prime_86257 : Nat.Prime 86257 := prime_of_valid (c := cert_86257) (by decide)
theorem prime_86263 : Nat.Prime 86263 := prime_of_valid (c := cert_86263) (by decide)
theorem prime_86269 : Nat.Prime 86269 := prime_of_valid (c := cert_86269) (by decide)
theorem prime_86291 : Nat.Prime 86291 := prime_of_valid (c := cert_86291) (by decide)
theorem prime_86293 : Nat.Prime 86293 := prime_of_valid (c := cert_86293) (by decide)
theorem prime_86297 : Nat.Prime 86297 := prime_of_valid (c := cert_86297) (by decide)
theorem prime_86311 : Nat.Prime 86311 := prime_of_valid (c := cert_86311) (by decide)
theorem prime_86323 : Nat.Prime 86323 := prime_of_valid (c := cert_86323) (by decide)
theorem prime_86341 : Nat.Prime 86341 := prime_of_valid (c := cert_86341) (by decide)
theorem prime_86351 : Nat.Prime 86351 := prime_of_valid (c := cert_86351) (by decide)
theorem prime_86353 : Nat.Prime 86353 := prime_of_valid (c := cert_86353) (by decide)
theorem prime_86357 : Nat.Prime 86357 := prime_of_valid (c := cert_86357) (by decide)
theorem prime_86369 : Nat.Prime 86369 := prime_of_valid (c := cert_86369) (by decide)
theorem prime_86371 : Nat.Prime 86371 := prime_of_valid (c := cert_86371) (by decide)
theorem prime_86381 : Nat.Prime 86381 := prime_of_valid (c := cert_86381) (by decide)
theorem prime_86389 : Nat.Prime 86389 := prime_of_valid (c := cert_86389) (by decide)
theorem prime_86399 : Nat.Prime 86399 := prime_of_valid (c := cert_86399) (by decide)
theorem prime_86413 : Nat.Prime 86413 := prime_of_valid (c := cert_86413) (by decide)
theorem prime_86423 : Nat.Prime 86423 := prime_of_valid (c := cert_86423) (by decide)
theorem prime_86441 : Nat.Prime 86441 := prime_of_valid (c := cert_86441) (by decide)
theorem prime_86453 : Nat.Prime 86453 := prime_of_valid (c := cert_86453) (by decide)
theorem prime_86461 : Nat.Prime 86461 := prime_of_valid (c := cert_86461) (by decide)
theorem prime_86467 : Nat.Prime 86467 := prime_of_valid (c := cert_86467) (by decide)
theorem prime_86477 : Nat.Prime 86477 := prime_of_valid (c := cert_86477) (by decide)
theorem prime_86491 : Nat.Prime 86491 := prime_of_valid (c := cert_86491) (by decide)
theorem prime_86501 : Nat.Prime 86501 := prime_of_valid (c := cert_86501) (by decide)
theorem prime_86509 : Nat.Prime 86509 := prime_of_valid (c := cert_86509) (by decide)
theorem prime_86531 : Nat.Prime 86531 := prime_of_valid (c := cert_86531) (by decide)
theorem prime_86533 : Nat.Prime 86533 := prime_of_valid (c := cert_86533) (by decide)
theorem prime_86539 : Nat.Prime 86539 := prime_of_valid (c := cert_86539) (by decide)
theorem prime_86573 : Nat.Prime 86573 := prime_of_valid (c := cert_86573) (by decide)
theorem prime_86587 : Nat.Prime 86587 := prime_of_valid (c := cert_86587) (by decide)
theorem prime_86599 : Nat.Prime 86599 := prime_of_valid (c := cert_86599) (by decide)
theorem prime_86677 : Nat.Prime 86677 := prime_of_valid (c := cert_86677) (by decide)
theorem prime_86689 : Nat.Prime 86689 := prime_of_valid (c := cert_86689) (by decide)
theorem prime_86693 : Nat.Prime 86693 := prime_of_valid (c := cert_86693) (by decide)
theorem prime_86711 : Nat.Prime 86711 := prime_of_valid (c := cert_86711) (by decide)
theorem prime_86719 : Nat.Prime 86719 := prime_of_valid (c := cert_86719) (by decide)
theorem prime_86729 : Nat.Prime 86729 := prime_of_valid (c := cert_86729) (by decide)
theorem prime_86753 : Nat.Prime 86753 := prime_of_valid (c := cert_86753) (by decide)
theorem prime_86767 : Nat.Prime 86767 := prime_of_valid (c := cert_86767) (by decide)
theorem prime_86771 : Nat.Prime 86771 := prime_of_valid (c := cert_86771) (by decide)
theorem prime_86783 : Nat.Prime 86783 := prime_of_valid (c := cert_86783) (by decide)
theorem prime_86813 : Nat.Prime 86813 := prime_of_valid (c := cert_86813) (by decide)
theorem prime_86837 : Nat.Prime 86837 := prime_of_valid (c := cert_86837) (by decide)
theorem prime_86843 : Nat.Prime 86843 := prime_of_valid (c := cert_86843) (by decide)
theorem prime_86851 : Nat.Prime 86851 := prime_of_valid (c := cert_86851) (by decide)
theorem prime_86861 : Nat.Prime 86861 := prime_of_valid (c := cert_86861) (by decide)
theorem prime_86869 : Nat.Prime 86869 := prime_of_valid (c := cert_86869) (by decide)
theorem prime_86923 : Nat.Prime 86923 := prime_of_valid (c := cert_86923) (by decide)
theorem prime_86927 : Nat.Prime 86927 := prime_of_valid (c := cert_86927) (by decide)
theorem prime_86929 : Nat.Prime 86929 := prime_of_valid (c := cert_86929) (by decide)
theorem prime_86939 : Nat.Prime 86939 := prime_of_valid (c := cert_86939) (by decide)
theorem prime_86951 : Nat.Prime 86951 := prime_of_valid (c := cert_86951) (by decide)
theorem prime_86959 : Nat.Prime 86959 := prime_of_valid (c := cert_86959) (by decide)
theorem prime_86969 : Nat.Prime 86969 := prime_of_valid (c := cert_86969) (by decide)
theorem prime_86981 : Nat.Prime 86981 := prime_of_valid (c := cert_86981) (by decide)
theorem prime_86993 : Nat.Prime 86993 := prime_of_valid (c := cert_86993) (by decide)
theorem prime_87011 : Nat.Prime 87011 := prime_of_valid (c := cert_87011) (by decide)
theorem prime_87013 : Nat.Prime 87013 := prime_of_valid (c := cert_87013) (by decide)
theorem prime_87037 : Nat.Prime 87037 := prime_of_valid (c := cert_87037) (by decide)
theorem prime_87041 : Nat.Prime 87041 := prime_of_valid (c := cert_87041) (by decide)
theorem prime_87049 : Nat.Prime 87049 := prime_of_valid (c := cert_87049) (by decide)
theorem prime_87071 : Nat.Prime 87071 := prime_of_valid (c := cert_87071) (by decide)
theorem prime_87083 : Nat.Prime 87083 := prime_of_valid (c := cert_87083) (by decide)
theorem prime_87103 : Nat.Prime 87103 := prime_of_valid (c := cert_87103) (by decide)
theorem prime_87107 : Nat.Prime 87107 := prime_of_valid (c := cert_87107) (by decide)
theorem prime_87119 : Nat.Prime 87119 := prime_of_valid (c := cert_87119) (by decide)
theorem prime_87121 : Nat.Prime 87121 := prime_of_valid (c := cert_87121) (by decide)
theorem prime_87133 : Nat.Prime 87133 := prime_of_valid (c := cert_87133) (by decide)
theorem prime_87149 : Nat.Prime 87149 := prime_of_valid (c := cert_87149) (by decide)
theorem prime_87151 : Nat.Prime 87151 := prime_of_valid (c := cert_87151) (by decide)
theorem prime_87179 : Nat.Prime 87179 := prime_of_valid (c := cert_87179) (by decide)
theorem prime_87181 : Nat.Prime 87181 := prime_of_valid (c := cert_87181) (by decide)
theorem prime_87187 : Nat.Prime 87187 := prime_of_valid (c := cert_87187) (by decide)
theorem prime_87211 : Nat.Prime 87211 := prime_of_valid (c := cert_87211) (by decide)
theorem prime_87221 : Nat.Prime 87221 := prime_of_valid (c := cert_87221) (by decide)
theorem prime_87223 : Nat.Prime 87223 := prime_of_valid (c := cert_87223) (by decide)
theorem prime_87251 : Nat.Prime 87251 := prime_of_valid (c := cert_87251) (by decide)
theorem prime_87253 : Nat.Prime 87253 := prime_of_valid (c := cert_87253) (by decide)
theorem prime_87257 : Nat.Prime 87257 := prime_of_valid (c := cert_87257) (by decide)
theorem prime_87277 : Nat.Prime 87277 := prime_of_valid (c := cert_87277) (by decide)
theorem prime_87281 : Nat.Prime 87281 := prime_of_valid (c := cert_87281) (by decide)
theorem prime_87293 : Nat.Prime 87293 := prime_of_valid (c := cert_87293) (by decide)
theorem prime_87299 : Nat.Prime 87299 := prime_of_valid (c := cert_87299) (by decide)
theorem prime_87313 : Nat.Prime 87313 := prime_of_valid (c := cert_87313) (by decide)
theorem prime_87317 : Nat.Prime 87317 := prime_of_valid (c := cert_87317) (by decide)
theorem prime_87323 : Nat.Prime 87323 := prime_of_valid (c := cert_87323) (by decide)
theorem prime_87337 : Nat.Prime 87337 := prime_of_valid (c := cert_87337) (by decide)
theorem prime_87359 : Nat.Prime 87359 := prime_of_valid (c := cert_87359) (by decide)
theorem prime_87403 : Nat.Prime 87403 := prime_of_valid (c := cert_87403) (by decide)
theorem prime_87421 : Nat.Prime 87421 := prime_of_valid (c := cert_87421) (by decide)
theorem prime_87427 : Nat.Prime 87427 := prime_of_valid (c := cert_87427) (by decide)
theorem prime_87433 : Nat.Prime 87433 := prime_of_valid (c := cert_87433) (by decide)
theorem prime_87473 : Nat.Prime 87473 := prime_of_valid (c := cert_87473) (by decide)
theorem prime_87481 : Nat.Prime 87481 := prime_of_valid (c := cert_87481) (by decide)
theorem prime_87511 : Nat.Prime 87511 := prime_of_valid (c := cert_87511) (by decide)
theorem prime_87517 : Nat.Prime 87517 := prime_of_valid (c := cert_87517) (by decide)
theorem prime_87523 : Nat.Prime 87523 := prime_of_valid (c := cert_87523) (by decide)
theorem prime_87539 : Nat.Prime 87539 := prime_of_valid (c := cert_87539) (by decide)
theorem prime_87541 : Nat.Prime 87541 := prime_of_valid (c := cert_87541) (by decide)
theorem prime_87547 : Nat.Prime 87547 := prime_of_valid (c := cert_87547) (by decide)
theorem prime_87553 : Nat.Prime 87553 := prime_of_valid (c := cert_87553) (by decide)
theorem prime_87559 : Nat.Prime 87559 := prime_of_valid (c := cert_87559) (by decide)
theorem prime_87583 : Nat.Prime 87583 := prime_of_valid (c := cert_87583) (by decide)
theorem prime_87587 : Nat.Prime 87587 := prime_of_valid (c := cert_87587) (by decide)
theorem prime_87589 : Nat.Prime 87589 := prime_of_valid (c := cert_87589) (by decide)
theorem prime_87613 : Nat.Prime 87613 := prime_of_valid (c := cert_87613) (by decide)
theorem prime_87623 : Nat.Prime 87623 := prime_of_valid (c := cert_87623) (by decide)
theorem prime_87629 : Nat.Prime 87629 := prime_of_valid (c := cert_87629) (by decide)
theorem prime_87631 : Nat.Prime 87631 := prime_of_valid (c := cert_87631) (by decide)
theorem prime_87643 : Nat.Prime 87643 := prime_of_valid (c := cert_87643) (by decide)
theorem prime_87649 : Nat.Prime 87649 := prime_of_valid (c := cert_87649) (by decide)
theorem prime_87671 : Nat.Prime 87671 := prime_of_valid (c := cert_87671) (by decide)
theorem prime_87679 : Nat.Prime 87679 := prime_of_valid (c := cert_87679) (by decide)
theorem prime_87683 : Nat.Prime 87683 := prime_of_valid (c := cert_87683) (by decide)
theorem prime_87691 : Nat.Prime 87691 := prime_of_valid (c := cert_87691) (by decide)
theorem prime_87701 : Nat.Prime 87701 := prime_of_valid (c := cert_87701) (by decide)
theorem prime_87719 : Nat.Prime 87719 := prime_of_valid (c := cert_87719) (by decide)
theorem prime_87721 : Nat.Prime 87721 := prime_of_valid (c := cert_87721) (by decide)
theorem prime_87739 : Nat.Prime 87739 := prime_of_valid (c := cert_87739) (by decide)
theorem prime_87743 : Nat.Prime 87743 := prime_of_valid (c := cert_87743) (by decide)
theorem prime_87751 : Nat.Prime 87751 := prime_of_valid (c := cert_87751) (by decide)
theorem prime_87767 : Nat.Prime 87767 := prime_of_valid (c := cert_87767) (by decide)
theorem prime_87793 : Nat.Prime 87793 := prime_of_valid (c := cert_87793) (by decide)
theorem prime_87797 : Nat.Prime 87797 := prime_of_valid (c := cert_87797) (by decide)
theorem prime_87803 : Nat.Prime 87803 := prime_of_valid (c := cert_87803) (by decide)
theorem prime_87811 : Nat.Prime 87811 := prime_of_valid (c := cert_87811) (by decide)
theorem prime_87833 : Nat.Prime 87833 := prime_of_valid (c := cert_87833) (by decide)
theorem prime_87853 : Nat.Prime 87853 := prime_of_valid (c := cert_87853) (by decide)
theorem prime_87887 : Nat.Prime 87887 := prime_of_valid (c := cert_87887) (by decide)
theorem prime_87943 : Nat.Prime 87943 := prime_of_valid (c := cert_87943) (by decide)
theorem prime_87959 : Nat.Prime 87959 := prime_of_valid (c := cert_87959) (by decide)
theorem prime_87961 : Nat.Prime 87961 := prime_of_valid (c := cert_87961) (by decide)
theorem prime_87977 : Nat.Prime 87977 := prime_of_valid (c := cert_87977) (by decide)
theorem prime_87991 : Nat.Prime 87991 := prime_of_valid (c := cert_87991) (by decide)
theorem prime_88001 : Nat.Prime 88001 := prime_of_valid (c := cert_88001) (by decide)
theorem prime_88007 : Nat.Prime 88007 := prime_of_valid (c := cert_88007) (by decide)
theorem prime_88019 : Nat.Prime 88019 := prime_of_valid (c := cert_88019) (by decide)
theorem prime_88037 : Nat.Prime 88037 := prime_of_valid (c := cert_88037) (by decide)
theorem prime_88069 : Nat.Prime 88069 := prime_of_valid (c := cert_88069) (by decide)
theorem prime_88079 : Nat.Prime 88079 := prime_of_valid (c := cert_88079) (by decide)
theorem prime_88093 : Nat.Prime 88093 := prime_of_valid (c := cert_88093) (by decide)
theorem prime_88117 : Nat.Prime 88117 := prime_of_valid (c := cert_88117) (by decide)
theorem prime_88169 : Nat.Prime 88169 := prime_of_valid (c := cert_88169) (by decide)
theorem prime_88211 : Nat.Prime 88211 := prime_of_valid (c := cert_88211) (by decide)
theorem prime_88223 : Nat.Prime 88223 := prime_of_valid (c := cert_88223) (by decide)
theorem prime_88241 : Nat.Prime 88241 := prime_of_valid (c := cert_88241) (by decide)
theorem prime_88261 : Nat.Prime 88261 := prime_of_valid (c := cert_88261) (by decide)
theorem prime_88289 : Nat.Prime 88289 := prime_of_valid (c := cert_88289) (by decide)
theorem prime_88301 : Nat.Prime 88301 := prime_of_valid (c := cert_88301) (by decide)
theorem prime_88321 : Nat.Prime 88321 := prime_of_valid (c := cert_88321) (by decide)
theorem prime_88327 : Nat.Prime 88327 := prime_of_valid (c := cert_88327) (by decide)
theorem prime_88337 : Nat.Prime 88337 := prime_of_valid (c := cert_88337) (by decide)
theorem prime_88339 : Nat.Prime 88339 := prime_of_valid (c := cert_88339) (by decide)
theorem prime_88379 : Nat.Prime 88379 := prime_of_valid (c := cert_88379) (by decide)
theorem prime_88397 : Nat.Prime 88397 := prime_of_valid (c := cert_88397) (by decide)
theorem prime_88411 : Nat.Prime 88411 := prime_of_valid (c := cert_88411) (by decide)
theorem prime_88423 : Nat.Prime 88423 := prime_of_valid (c := cert_88423) (by decide)
theorem prime_88427 : Nat.Prime 88427 := prime_of_valid (c := cert_88427) (by decide)
theorem prime_88463 : Nat.Prime 88463 := prime_of_valid (c := cert_88463) (by decide)
theorem prime_88469 : Nat.Prime 88469 := prime_of_valid (c := cert_88469) (by decide)
theorem prime_88471 : Nat.Prime 88471 := prime_of_valid (c := cert_88471) (by decide)
theorem prime_88493 : Nat.Prime 88493 := prime_of_valid (c := cert_88493) (by decide)
theorem prime_88499 : Nat.Prime 88499 := prime_of_valid (c := cert_88499) (by decide)
theorem prime_88513 : Nat.Prime 88513 := prime_of_valid (c := cert_88513) (by decide)
theorem prime_88523 : Nat.Prime 88523 := prime_of_valid (c := cert_88523) (by decide)
theorem prime_88589 : Nat.Prime 88589 := prime_of_valid (c := cert_88589) (by decide)
theorem prime_88591 : Nat.Prime 88591 := prime_of_valid (c := cert_88591) (by decide)
theorem prime_88607 : Nat.Prime 88607 := prime_of_valid (c := cert_88607) (by decide)
theorem prime_88609 : Nat.Prime 88609 := prime_of_valid (c := cert_88609) (by decide)
theorem prime_88643 : Nat.Prime 88643 := prime_of_valid (c := cert_88643) (by decide)
theorem prime_88651 : Nat.Prime 88651 := prime_of_valid (c := cert_88651) (by decide)
theorem prime_88661 : Nat.Prime 88661 := prime_of_valid (c := cert_88661) (by decide)
theorem prime_88663 : Nat.Prime 88663 := prime_of_valid (c := cert_88663) (by decide)
theorem prime_88667 : Nat.Prime 88667 := prime_of_valid (c := cert_88667) (by decide)
theorem prime_88721 : Nat.Prime 88721 := prime_of_valid (c := cert_88721) (by decide)
theorem prime_88741 : Nat.Prime 88741 := prime_of_valid (c := cert_88741) (by decide)
theorem prime_88747 : Nat.Prime 88747 := prime_of_valid (c := cert_88747) (by decide)
theorem prime_88771 : Nat.Prime 88771 := prime_of_valid (c := cert_88771) (by decide)
theorem prime_88789 : Nat.Prime 88789 := prime_of_valid (c := cert_88789) (by decide)
theorem prime_88793 : Nat.Prime 88793 := prime_of_valid (c := cert_88793) (by decide)
theorem prime_88799 : Nat.Prime 88799 := prime_of_valid (c := cert_88799) (by decide)
theorem prime_88801 : Nat.Prime 88801 := prime_of_valid (c := cert_88801) (by decide)
theorem prime_88811 : Nat.Prime 88811 := prime_of_valid (c := cert_88811) (by decide)
theorem prime_88813 : Nat.Prime 88813 := prime_of_valid (c := cert_88813) (by decide)
theorem prime_88817 : Nat.Prime 88817 := prime_of_valid (c := cert_88817) (by decide)
theorem prime_88819 : Nat.Prime 88819 := prime_of_valid (c := cert_88819) (by decide)
theorem prime_88843 : Nat.Prime 88843 := prime_of_valid (c := cert_88843) (by decide)
theorem prime_88853 : Nat.Prime 88853 := prime_of_valid (c := cert_88853) (by decide)
theorem prime_88861 : Nat.Prime 88861 := prime_of_valid (c := cert_88861) (by decide)
theorem prime_88867 : Nat.Prime 88867 := prime_of_valid (c := cert_88867) (by decide)
theorem prime_88873 : Nat.Prime 88873 := prime_of_valid (c := cert_88873) (by decide)

#print axioms Elkies28.PrattData.prime_88873

end Elkies28.PrattData
